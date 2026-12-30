module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.LaurentWeightedAlgebra
public import TruthMines.Results.JacobianConjecture.Statement


/-!
# Unconditional Homogeneous Joseph Lemma 2.2, `[GGV1]` Lemma 2.3, Theorem 2.6 (`central`), and `esquina(3)` Direction Determination

Complete, unconditional characteristic-zero proofs in both the polynomial-Laurent algebra
`L^{(1)} = K[x^{±1}, y]` (`LaurentPolyY K`, hence `L^{(l)} = K[x^{±1/l}, y]` via `t = x^{1/l}`)
and the bivariate polynomial ring `L = K[x, y]` (`MvPolynomial (Fin 2) K`) of the foundational
theorems left open/conditional in McCrary's GGHV dependency-closure workspace
(`doi:10.5281/zenodo.24646113`, Waves 34–35, 2026-11-29):

1. **Equal-weight commutation proportionality** (`laurent_equal_weight_commutation_proportional`):
   nonzero `(ρ, σ)`-homogeneous elements `U, V` of equal weight commuting with `B` (`v(B) ≠ 0`)
   are nonzero scalar multiples `U = C λ * V` (bypassing `[GGV1]` Proposition 2.1(2b)).
2. **Planar/Laurent Keller algebraic independence & `[GGV1]` Lemma 2.3 (`Lema Joseph`)**
   (`evalPQ_injective_of_laurentKeller`, `laurent_joseph_commutator_lemma`): for any Keller pair
   `[P, Q] = C c` (`c ≠ 0`) and `(ρ, σ)` with `gcd(ρ, σ) = 1` and `v_{ρ,σ}(P) ≠ 0`, `P` and `Q`
   are algebraically independent over `K`, and finite top-weight peeling produces
   `G₀ ∈ K[P, Q] \ {0}` with `[ℓ(G₀), ℓ(P)] ≠ 0`, `[[ℓ(G₀), ℓ(P)], ℓ(P)] = 0`, and
   `[ℓ(G_i), ℓ(P)] = 0` for all `i ≥ 1` (`G_{i+1} = [G_i, P]`).
3. **Homogeneous Joseph (1975) Lemma 2.2 & Sharpness** (`laurent_homogeneous_joseph_lemma`,
   `joseph_lemma_fails_for_negative_weight`): for `gcd(ρ, σ) = 1`, `ρ + σ > 0`, and nonzero
   `(ρ, σ)`-homogeneous `A, B ∈ L^{(1)}` with `v_{ρ,σ}(B) > 0`, `[A, B] ≠ 0`, and
   `[[A, B], B] = 0`, `[A, B]` divides `A * B` in `L^{(1)}` with `(ρ, σ)`-homogeneous quotient `F`
   of weight `ρ + σ` satisfying `[F, B] = B` and lying in `K[x, y]` whenever `A, B ∈ K[x, y]`;
   conversely, an explicit counterexample at `(ρ, σ) = (1, 1)` with `v_{1,1}(B) = -1 < 0` proves
   that `v_{ρ,σ}(B) > 0` cannot be omitted.
4. **Unconditional `[GGV1]` Theorem 2.6 (`\label{central}`)** (`laurent_central_theorem`,
   `polynomial_central_theorem`): full unconditional proof of all items (1)–(5), discharging
   `Central26` and `JosephData` over every characteristic-zero field `K`.
5. **Unconditional `[GGV1]` Proposition 8.2(3) direction determination**
   (`esquina3_direction_unconditional`): discharges the `central(2)(3)(4)` and `F no es monomio`
   premises for `a' ∈ {-2, -3}` and `(a', b') = (1, 1)` on actual Laurent Keller pairs.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

open scoped Classical
open UniqueFactorizationMonoid TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

/-! ### 1. Univariate Wronskian Proportionality and Euler-UFD Divisibility Kernel -/

section UnivariateKernel

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem coeff_derivative_mul_top {p q : Polynomial K}
    (hpos : 1 ≤ p.natDegree + q.natDegree) :
    (p.derivative * q).coeff (p.natDegree + q.natDegree - 1) =
      (p.natDegree : K) * p.coeff p.natDegree * q.coeff q.natDegree := by
  rw [Polynomial.coeff_mul]
  by_cases hp0 : p.natDegree = 0
  · rw [Finset.sum_eq_zero]
    · simp [hp0]
    · intro x hx
      have hsum : x.1 + x.2 = q.natDegree - 1 := by
        have := Finset.mem_antidiagonal.mp hx; omega
      have hx2 : x.2 < q.natDegree := by omega
      have hdeg_p : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
      rw [hdeg_p, Polynomial.derivative_C, Polynomial.coeff_zero, zero_mul]
  · have hmem : (p.natDegree - 1, q.natDegree) ∈
        Finset.antidiagonal (p.natDegree + q.natDegree - 1) := by
      rw [Finset.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single (p.natDegree - 1, q.natDegree)]
    · rw [Polynomial.coeff_derivative]
      have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
      rw [h1]
      have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
        simpa using congrArg (Nat.cast (R := K)) h1
      rw [hcast]
      ring
    · intro x hx hne
      have hsum : x.1 + x.2 = p.natDegree + q.natDegree - 1 := Finset.mem_antidiagonal.mp hx
      by_cases hx2 : q.natDegree < x.2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2, mul_zero]
      · have hx1 : p.natDegree < x.1 + 1 := by
          have : x.2 ≠ q.natDegree := fun h => hne (Prod.ext (by omega) h)
          omega
        rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt hx1,
          zero_mul, zero_mul]
    · intro hn; exact absurd hmem hn

/-- In characteristic zero, `u' v = u v'` with `v ≠ 0` implies `u = C λ * v`. -/
theorem eq_C_mul_of_derivative_wronskian {u v : Polynomial K} (hv : v ≠ 0)
    (hw : u.derivative * v = u * v.derivative) :
    ∃ c : K, u = Polynomial.C c * v := by
  have eq_deg : ∀ {p q : Polynomial K}, p ≠ 0 → q ≠ 0 →
      p.derivative * q = p * q.derivative → p.natDegree = q.natDegree := by
    intro p q hp hq hpq
    by_cases hsum : p.natDegree + q.natDegree = 0
    · omega
    · have hpos : 1 ≤ p.natDegree + q.natDegree := by omega
      have hpos' : 1 ≤ q.natDegree + p.natDegree := by omega
      have hc1 := coeff_derivative_mul_top hpos
      have hc2 := coeff_derivative_mul_top hpos'
      rw [add_comm q.natDegree p.natDegree] at hc2
      have heq : (p.derivative * q).coeff (p.natDegree + q.natDegree - 1) =
          (q.derivative * p).coeff (p.natDegree + q.natDegree - 1) := by
        rw [hpq, mul_comm]
      rw [hc1, hc2] at heq
      have hlp : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hlq : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
      have hK : (p.natDegree : K) = (q.natDegree : K) := by
        apply mul_right_cancel₀ (mul_ne_zero hlp hlq)
        linear_combination heq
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

omit [CharZero K] in
private theorem natDegree_pos_of_irreducible {p : Polynomial K} (hp : Irreducible p) :
    1 ≤ p.natDegree := by
  by_contra h
  have h0 : p.natDegree = 0 := by omega
  have heq := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hc : p.coeff 0 ≠ 0 := by
    intro hc0
    apply hp.ne_zero
    rw [heq, hc0, map_zero]
  rw [heq] at hp
  exact hp.not_isUnit (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc))

private theorem not_dvd_derivative_of_irreducible {p : Polynomial K} (hp : Irreducible p) :
    ¬ (p ∣ p.derivative) := by
  have hdeg : 1 ≤ p.natDegree := natDegree_pos_of_irreducible hp
  have hderiv_ne : p.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => q.coeff (p.natDegree - 1)) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
    rw [h1] at hc
    have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by exact_mod_cast h1
    rw [hcast] at hc
    have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
    have hnat : (p.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hlead hnat hc
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
  have hlt := Polynomial.natDegree_derivative_lt (show p.natDegree ≠ 0 by omega)
  omega

omit [CharZero K] in
private theorem extract_prime_power {p : Polynomial K} (hp : Irreducible p) :
    ∀ {f : Polynomial K}, f ≠ 0 →
      ∃ (k : ℕ) (f₀ : Polynomial K), f₀ ≠ 0 ∧ f = p ^ k * f₀ ∧ ¬ (p ∣ f₀) := by
  have hdeg_p : 1 ≤ p.natDegree := natDegree_pos_of_irreducible hp
  intro f hf
  suffices ∀ n : ℕ, ∀ g : Polynomial K, g.natDegree ≤ n → g ≠ 0 →
      ∃ (k : ℕ) (g₀ : Polynomial K), g₀ ≠ 0 ∧ g = p ^ k * g₀ ∧ ¬ (p ∣ g₀) by
    exact this f.natDegree f le_rfl hf
  intro n
  induction n with
  | zero =>
    intro g hg0 hgne
    refine ⟨0, g, hgne, by simp, ?_⟩
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hgne
    omega
  | succ n ih =>
    intro g hgle hgne
    by_cases hdvd : p ∣ g
    · rcases hdvd with ⟨q, rfl⟩
      have hqne : q ≠ 0 := right_ne_zero_of_mul hgne
      have hqdeg : q.natDegree ≤ n := by
        have hm := Polynomial.natDegree_mul hp.ne_zero hqne
        omega
      obtain ⟨k, q₀, hq₀ne, rfl, hnot⟩ := ih q hqdeg hqne
      refine ⟨k + 1, q₀, hq₀ne, ?_, hnot⟩
      rw [pow_succ']; ring
    · exact ⟨0, g, hgne, by simp, hdvd⟩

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
field `K`, if nonzero polynomials `a, b, c ∈ K[X]` and `w₁, w₂ ∈ K[X]` (`w₂ ≠ 0`, `w₁` coprime to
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

end UnivariateKernel

/-! ### 2. `(0, σ)`-Homogeneous `x`-Extraction and General Equal-Weight Commutation -/

section HomogeneousLiftAndProportionality

variable {K : Type*} [Field K]

/-- Minimum `x`-exponent of a nonzero `P : LaurentPolyY K`. -/
noncomputable def minXExp (P : LaurentPolyY K) : ℤ :=
  if h : P.coeff.support.Nonempty then P.coeff.support.inf' h Prod.fst else 0

theorem minXExp_le {P : LaurentPolyY K} {p : ℤ × ℕ} (hp : p ∈ P.coeff.support) :
    minXExp P ≤ p.1 := by
  have hne : P.coeff.support.Nonempty := ⟨p, hp⟩
  unfold minXExp
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le Prod.fst hp

theorem exists_mem_support_minXExp {P : LaurentPolyY K} (hP : P ≠ 0) :
    ∃ p ∈ P.coeff.support, p.1 = minXExp P := by
  have hne : P.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hP (AddMonoidAlgebra.ext (Finsupp.support_eq_empty.mp hemp))
  obtain ⟨p, hp, hmin⟩ := Finset.exists_mem_eq_inf' hne Prod.fst
  refine ⟨p, hp, ?_⟩
  unfold minXExp
  simp [hne, hmin]

/-- For `(0, σ)`-homogeneous `P ≠ 0` (`σ ∈ {1, -1}`), every `(i, j) ∈ P.support` has fixed
`y`-exponent `j₀` and shifts by `-minXExp P` into a univariate polynomial in `X` with nonzero
constant term. -/
noncomputable def xShiftPoly (N : ℤ) (j₀ : ℕ) (P : LaurentPolyY K) : Polynomial K :=
  ∑ p ∈ P.coeff.support.filter (fun p => p.2 = j₀ ∧ 0 ≤ p.1 + N),
    Polynomial.monomial (p.1 + N).toNat (P.coeff p)

/-- Reconstruction of a `(0, σ)`-homogeneous Laurent polynomial from a univariate polynomial in `x`
at fixed `y`-degree `j₀` and `x`-shift `-N`. -/
noncomputable def ofXShiftPoly (N : ℤ) (j₀ : ℕ) (f : Polynomial K) : LaurentPolyY K :=
  ∑ k ∈ f.support, monom ((k : ℤ) - N) j₀ (f.coeff k)

private theorem coeff_ofXShiftPoly (N : ℤ) (j₀ : ℕ) (f : Polynomial K) (i : ℤ) (j : ℕ) :
    (ofXShiftPoly N j₀ f).coeff (i, j) =
      if j = j₀ ∧ 0 ≤ i + N then f.coeff (i + N).toNat else 0 := by
  unfold ofXShiftPoly
  rw [coeff_sum]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, hiN⟩
    by_cases hmem : (i + N).toNat ∈ f.support
    · rw [Finset.sum_eq_single (i + N).toNat]
      · rw [coeff_monom]
        have h1 : ((((i + N).toNat : ℕ) : ℤ) - N, j) = (i, j) :=
          Prod.ext (by omega) rfl
        simp only [h1, ↓reduceIte]
      · intro k _ hk
        have hne : (((k : ℤ) - N), j) ≠ (i, j) := by
          intro heq
          have := (Prod.mk.inj heq).1
          apply hk; omega
        rw [coeff_monom]; simp only [hne, ↓reduceIte]
      · intro hn; exact absurd hmem hn
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.notMem_support_iff.mp hmem).symm
      · intro k hk
        have hne : (((k : ℤ) - N), j) ≠ (i, j) := by
          intro heq
          have := (Prod.mk.inj heq).1
          have hkeq : k = (i + N).toNat := by omega
          exact hmem (hkeq ▸ hk)
        rw [coeff_monom]; simp only [hne, ↓reduceIte]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (((k : ℤ) - N), j₀) ≠ (i, j) := by
      intro heq
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      exact hcond ⟨h2.symm, by omega⟩
    rw [coeff_monom]; simp only [hne, ↓reduceIte]

private theorem ofXShiftPoly_mul (N₁ N₂ : ℤ) (j₁ j₂ : ℕ) (f g : Polynomial K) :
    ofXShiftPoly N₁ j₁ f * ofXShiftPoly N₂ j₂ g =
      ofXShiftPoly (N₁ + N₂) (j₁ + j₂) (f * g) := by
  unfold ofXShiftPoly
  have hLHS : (∑ k ∈ f.support, monom ((k : ℤ) - N₁) j₁ (f.coeff k)) *
      (∑ l ∈ g.support, monom ((l : ℤ) - N₂) j₂ (g.coeff l)) =
      ∑ k ∈ f.support, ∑ l ∈ g.support,
        monom (((k + l : ℕ) : ℤ) - (N₁ + N₂)) (j₁ + j₂) (f.coeff k * g.coeff l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [monom_mul_monom]
    have hi : ((k : ℤ) - N₁) + ((l : ℤ) - N₂) = ((k + l : ℕ) : ℤ) - (N₁ + N₂) := by
      push_cast; ring
    rw [hi]
  rw [hLHS]
  have hfg : f * g = ∑ k ∈ f.support, ∑ l ∈ g.support,
      Polynomial.monomial (k + l) (f.coeff k * g.coeff l) := by
    conv_lhs => rw [f.as_sum_support, g.as_sum_support]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Polynomial.monomial_mul_monomial k l (f.coeff k) (g.coeff l)
  apply ext_coeff
  intro i j
  rw [coeff_sum]
  change _ = (ofXShiftPoly (N₁ + N₂) (j₁ + j₂) (f * g)).coeff (i, j)
  rw [coeff_ofXShiftPoly, hfg, Polynomial.finsetSum_coeff]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, hiN⟩
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_monom, Polynomial.coeff_monomial]
    by_cases hkl : k + l = (i + (N₁ + N₂)).toNat
    · have heq : (((k + l : ℕ) : ℤ) - (N₁ + N₂), j₁ + j₂) = (i, j₁ + j₂) :=
        Prod.ext (by omega) rfl
      rw [heq]; simp only [hkl, ↓reduceIte]
    · have hne : (((k + l : ℕ) : ℤ) - (N₁ + N₂), j₁ + j₂) ≠ (i, j₁ + j₂) := by
        intro heq; have := (Prod.mk.inj heq).1; apply hkl; omega
      simp only [hkl, hne, ↓reduceIte]
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hne : (((k + l : ℕ) : ℤ) - (N₁ + N₂), j₁ + j₂) ≠ (i, j) := by
      intro heq
      have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
      exact hcond ⟨h2.symm, by omega⟩
    rw [coeff_monom]; simp only [hne, ↓reduceIte]

private theorem laurentBracket_ofXShiftPoly (N₁ N₂ : ℤ) (j₁ j₂ : ℕ) (f g : Polynomial K)
    (hj : 1 ≤ j₁ + j₂) :
    laurentBracket (ofXShiftPoly N₁ j₁ f) (ofXShiftPoly N₂ j₂ g) =
      ofXShiftPoly (N₁ + N₂ + 1) (j₁ + j₂ - 1)
        (Polynomial.X *
            (Polynomial.C ((j₂ : ℤ) : K) * f.derivative * g -
              Polynomial.C ((j₁ : ℤ) : K) * f * g.derivative) +
          Polynomial.C (((j₁ : ℤ) * N₂ - (j₂ : ℤ) * N₁ : ℤ) : K) * (f * g)) := by
  have hlin : ∀ (a : ℕ) (ca : K) (b : ℕ) (cb : K),
      laurentBracket (monom ((a : ℤ) - N₁) j₁ ca) (monom ((b : ℤ) - N₂) j₂ cb) =
        ofXShiftPoly (N₁ + N₂ + 1) (j₁ + j₂ - 1)
          (Polynomial.X *
              (Polynomial.C ((j₂ : ℤ) : K) * (Polynomial.monomial a ca).derivative *
                  Polynomial.monomial b cb -
                Polynomial.C ((j₁ : ℤ) : K) * Polynomial.monomial a ca *
                  (Polynomial.monomial b cb).derivative) +
            Polynomial.C (((j₁ : ℤ) * N₂ - (j₂ : ℤ) * N₁ : ℤ) : K) *
              (Polynomial.monomial a ca * Polynomial.monomial b cb)) := by
    intro a ca b cb
    have hjnot0 : ¬ (j₁ = 0 ∧ j₂ = 0) := by omega
    rw [laurentBracket_monom]
    simp only [hjnot0, ↓reduceIte]
    rw [Polynomial.derivative_monomial, Polynomial.derivative_monomial]
    have hpoly :
        Polynomial.X *
            (Polynomial.C ((j₂ : ℤ) : K) * Polynomial.monomial (a - 1) (ca * (a : K)) *
                Polynomial.monomial b cb -
              Polynomial.C ((j₁ : ℤ) : K) * Polynomial.monomial a ca *
                Polynomial.monomial (b - 1) (cb * (b : K))) +
          Polynomial.C (((j₁ : ℤ) * N₂ - (j₂ : ℤ) * N₁ : ℤ) : K) *
            (Polynomial.monomial a ca * Polynomial.monomial b cb) =
        Polynomial.monomial (a + b)
          (((((a : ℤ) - N₁) * (j₂ : ℤ) - (j₁ : ℤ) * ((b : ℤ) - N₂) : ℤ) : K) * (ca * cb)) := by
      have hm1 : Polynomial.X *
          (Polynomial.C ((j₂ : ℤ) : K) * Polynomial.monomial (a - 1) (ca * (a : K)) *
            Polynomial.monomial b cb) =
          Polynomial.monomial (a + b) (((j₂ : ℤ) : K) * (a : K) * (ca * cb)) := by
        by_cases ha0 : a = 0
        · simp [ha0]
        · rw [Polynomial.C_mul_monomial, Polynomial.monomial_mul_monomial,
            ← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial]
          have he : 1 + (a - 1 + b) = a + b := by omega
          rw [he]; congr 1; ring
      have hm2 : Polynomial.X *
          (Polynomial.C ((j₁ : ℤ) : K) * Polynomial.monomial a ca *
            Polynomial.monomial (b - 1) (cb * (b : K))) =
          Polynomial.monomial (a + b) (((j₁ : ℤ) : K) * (b : K) * (ca * cb)) := by
        by_cases hb0 : b = 0
        · simp [hb0]
        · rw [Polynomial.C_mul_monomial, Polynomial.monomial_mul_monomial,
            ← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial]
          have he : 1 + (a + (b - 1)) = a + b := by omega
          rw [he]; congr 1; ring
      rw [mul_sub, hm1, hm2, Polynomial.monomial_mul_monomial, Polynomial.C_mul_monomial,
        ← map_sub (Polynomial.monomial (a + b)),
        ← map_add (Polynomial.monomial (a + b))]
      congr 1; push_cast; ring
    rw [hpoly]
    apply ext_coeff
    intro i j
    rw [coeff_monom, coeff_ofXShiftPoly, Polynomial.coeff_monomial]
    have hi_eq : ((a : ℤ) - N₁) + ((b : ℤ) - N₂) - 1 = ((a + b : ℕ) : ℤ) - (N₁ + N₂ + 1) := by
      push_cast; ring
    rw [hi_eq]
    by_cases hmatch : (((a + b : ℕ) : ℤ) - (N₁ + N₂ + 1), j₁ + j₂ - 1) = (i, j)
    · have h1 := (Prod.mk.inj hmatch).1
      have h2 := (Prod.mk.inj hmatch).2
      have hcond : j = j₁ + j₂ - 1 ∧ 0 ≤ i + (N₁ + N₂ + 1) := ⟨h2.symm, by omega⟩
      have hab : a + b = (i + (N₁ + N₂ + 1)).toNat := by omega
      rw [hmatch]; simp only [hcond, and_self, hab, ↓reduceIte]
    · split_ifs with hcond hab
      · exfalso; apply hmatch
        ext; · dsimp; omega
        · exact hcond.1.symm
      · rfl
      · rfl
  have ofX_add : ∀ A B : Polynomial K,
      ofXShiftPoly (N₁ + N₂ + 1) (j₁ + j₂ - 1) (A + B) =
        ofXShiftPoly (N₁ + N₂ + 1) (j₁ + j₂ - 1) A +
          ofXShiftPoly (N₁ + N₂ + 1) (j₁ + j₂ - 1) B := by
    intro A B
    apply ext_coeff; intro i j
    rw [coeff_add, coeff_ofXShiftPoly, coeff_ofXShiftPoly, coeff_ofXShiftPoly]
    split_ifs <;> simp [Polynomial.coeff_add]
  have ofX_zero : ofXShiftPoly (N₁ + N₂ + 1) (j₁ + j₂ - 1) (0 : Polynomial K) = 0 := by
    unfold ofXShiftPoly; simp
  have ofX_sum : ∀ (s : Finset ℕ) (F : ℕ → Polynomial K),
      ofXShiftPoly (N₁ + N₂ + 1) (j₁ + j₂ - 1) (∑ x ∈ s, F x) =
        ∑ x ∈ s, ofXShiftPoly (N₁ + N₂ + 1) (j₁ + j₂ - 1) (F x) := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => simp [ofX_zero]
    | cons x s hxs ih => rw [Finset.sum_cons, Finset.sum_cons, ofX_add, ih]
  let bilin (u v : Polynomial K) : Polynomial K :=
    Polynomial.X *
      (Polynomial.C ((j₂ : ℤ) : K) * u.derivative * v -
        Polynomial.C ((j₁ : ℤ) : K) * u * v.derivative) +
      Polynomial.C (((j₁ : ℤ) * N₂ - (j₂ : ℤ) * N₁ : ℤ) : K) * (u * v)
  have bilin_sum_left : ∀ (s : Finset ℕ) (U : ℕ → Polynomial K) (v : Polynomial K),
      bilin (∑ a ∈ s, U a) v = ∑ a ∈ s, bilin (U a) v := by
    intro s U v
    induction s using Finset.cons_induction with
    | empty => dsimp [bilin]; simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      dsimp [bilin]; rw [map_add]; ring
  have bilin_sum_right : ∀ (u : Polynomial K) (s : Finset ℕ) (V : ℕ → Polynomial K),
      bilin u (∑ b ∈ s, V b) = ∑ b ∈ s, bilin u (V b) := by
    intro u s V
    induction s using Finset.cons_induction with
    | empty => dsimp [bilin]; simp
    | cons b s _ ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      dsimp [bilin]; rw [map_add]; ring
  change laurentBracket (∑ a ∈ f.support, monom ((a : ℤ) - N₁) j₁ (f.coeff a))
      (∑ b ∈ g.support, monom ((b : ℤ) - N₂) j₂ (g.coeff b)) =
    ofXShiftPoly (N₁ + N₂ + 1) (j₁ + j₂ - 1) (bilin f g)
  have hfg_sum : bilin f g =
      ∑ a ∈ f.support, ∑ b ∈ g.support,
        bilin (Polynomial.monomial a (f.coeff a)) (Polynomial.monomial b (g.coeff b)) := by
    conv_lhs => rw [f.as_sum_support, g.as_sum_support]
    rw [bilin_sum_left]
    refine Finset.sum_congr rfl fun a _ => bilin_sum_right _ _ _
  rw [hfg_sum, laurentBracket_sum_left, ofX_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [laurentBracket_sum_right, ofX_sum]
  refine Finset.sum_congr rfl fun b _ => hlin a (f.coeff a) b (g.coeff b)

private theorem decompose_rho_zero {σ d : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {P : LaurentPolyY K} (hP0 : P ≠ 0) (hP : IsWeightedHomog 0 σ d P) :
    ∃ (j₀ : ℕ) (N : ℤ) (f : Polynomial K),
      (j₀ : ℤ) = σ * d ∧
      N = -minXExp P ∧
      f ≠ 0 ∧
      f.coeff 0 ≠ 0 ∧
      P = ofXShiftPoly N j₀ f := by
  obtain ⟨pmin, hpmin, hpmin_eq⟩ := exists_mem_support_minXExp hP0
  have hwp0 : σ * (pmin.2 : ℤ) = d := by
    have := hP pmin hpmin; unfold weight at this; linarith
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hj₀_eq : (pmin.2 : ℤ) = σ * d := by
    calc (pmin.2 : ℤ) = (σ * σ) * (pmin.2 : ℤ) := by rw [hσ2, one_mul]
      _ = σ * (σ * (pmin.2 : ℤ)) := by ring
      _ = σ * d := by rw [hwp0]
  let j₀ : ℕ := pmin.2
  let N : ℤ := -minXExp P
  let f : Polynomial K := xShiftPoly N j₀ P
  have hp_all : ∀ p ∈ P.coeff.support, p.2 = j₀ ∧ 0 ≤ p.1 + N := by
    intro p hp
    have hwp : σ * (p.2 : ℤ) = d := by
      have := hP p hp; unfold weight at this; linarith
    have hj : (p.2 : ℤ) = (j₀ : ℤ) := by
      have : (p.2 : ℤ) = (σ * σ) * (p.2 : ℤ) := by rw [hσ2, one_mul]
      rw [this, mul_assoc, hwp, ← hj₀_eq]
    have hi : minXExp P ≤ p.1 := minXExp_le hp
    exact ⟨Int.ofNat.inj hj, by dsimp [N]; omega⟩
  have hf_coeff : ∀ k : ℕ, f.coeff k = P.coeff ((k : ℤ) - N, j₀) := by
    intro k
    dsimp [f, xShiftPoly]
    rw [Polynomial.finsetSum_coeff]
    by_cases hmem : ((k : ℤ) - N, j₀) ∈ P.coeff.support
    · rw [Finset.sum_eq_single ((k : ℤ) - N, j₀)]
      · simp
      · intro b hb hne
        have hb' := (Finset.mem_filter.mp hb).2
        have hkne : (b.1 + N).toNat ≠ k := by
          intro heq; apply hne
          ext; · dsimp; omega
          · exact hb'.1
        simp [Polynomial.coeff_monomial, hkne]
      · intro hn
        exact absurd (Finset.mem_filter.mpr ⟨hmem, rfl, by omega⟩) hn
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
      · intro b hb
        have hb1 := (Finset.mem_filter.mp hb).1
        have hb2 := (Finset.mem_filter.mp hb).2
        have hkne : (b.1 + N).toNat ≠ k := by
          intro heq; apply hmem
          have hbeq : b = ((k : ℤ) - N, j₀) :=
            Prod.ext (by omega) hb2.1
          exact hbeq ▸ hb1
        simp [Polynomial.coeff_monomial, hkne]
  have hf0 : f.coeff 0 ≠ 0 := by
    rw [hf_coeff 0]
    have hpt : (((0 : ℕ) : ℤ) - N, j₀) = pmin := by
      ext; · dsimp [N]; omega
      · rfl
    rw [hpt]
    exact Finsupp.mem_support_iff.mp hpmin
  have hf_ne : f ≠ 0 := fun h0 => hf0 (by simp [h0])
  refine ⟨j₀, N, f, hj₀_eq, rfl, hf_ne, hf0, ?_⟩
  apply ext_coeff
  intro i j
  rw [coeff_ofXShiftPoly]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, hiN⟩
    rw [hf_coeff]
    have h1 : (((i + N).toNat : ℕ) : ℤ) - N = i := by omega
    rw [h1]
  · by_contra hne
    exact hcond (hp_all (i, j) (Finsupp.mem_support_iff.mpr hne))

/-- **Equal-weight commutation proportionality**: if `gcd(ρ, σ) = 1`, `B, U, V ∈ L^{(1)} \ {0}` are
`(ρ, σ)`-homogeneous with `v(B) = dB ≠ 0`, `v(U) = d = v(V)`, and `[B, U] = [B, V] = 0`, then
`U = C λ * V` for a nonzero scalar `λ ∈ K`. -/
theorem laurent_equal_weight_commutation_proportional [CharZero K] {ρ σ dB d : ℤ}
    (hgcd : Int.gcd ρ σ = 1) (hdB : dB ≠ 0)
    {B U V : LaurentPolyY K} (hB0 : B ≠ 0) (hU0 : U ≠ 0) (hV0 : V ≠ 0)
    (hB : IsWeightedHomog ρ σ dB B) (hU : IsWeightedHomog ρ σ d U) (hV : IsWeightedHomog ρ σ d V)
    (hBU : laurentBracket B U = 0) (hBV : laurentBracket B V = 0) :
    ∃ c : K, c ≠ 0 ∧ U = C c * V := by
  by_cases hρ : ρ ≠ 0
  · have hb_ne : dehomX B ≠ 0 := fun h0 => hB0
      (dehomX_injective_of_isWeightedHomog hρ hB (isWeightedHomog_zero ρ σ dB)
        (by simpa using h0))
    have hv_ne : dehomX V ≠ 0 := fun h0 => hV0
      (dehomX_injective_of_isWeightedHomog hρ hV (isWeightedHomog_zero ρ σ d)
        (by simpa using h0))
    have eqU := dehomX_laurentBracket_of_isWeightedHomog hB hU
    have eqV := dehomX_laurentBracket_of_isWeightedHomog hB hV
    rw [hBU, map_zero, mul_zero] at eqU
    rw [hBV, map_zero, mul_zero] at eqV
    have hcomb : Polynomial.C (dB : K) * dehomX B *
        ((dehomX U).derivative * dehomX V - dehomX U * (dehomX V).derivative) = 0 := by
      linear_combination eqV * dehomX U - eqU * dehomX V
    have hdBK : (Polynomial.C (dB : K) : Polynomial K) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (by exact_mod_cast hdB)
    have hwronsk : (dehomX U).derivative * dehomX V = dehomX U * (dehomX V).derivative :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero hdBK hb_ne))
    obtain ⟨c, hc_eq⟩ := eq_C_mul_of_derivative_wronskian hv_ne hwronsk
    have hUV : U = C c * V := by
      apply dehomX_injective_of_isWeightedHomog hρ hU (isWeightedHomog_C_mul c hV)
      rw [map_mul, dehomX_C, hc_eq]
    have hc_ne : c ≠ 0 := by
      intro hc0; apply hU0; rw [hUV, hc0, C_zero, zero_mul]
    exact ⟨c, hc_ne, hUV⟩
  · push Not at hρ
    subst hρ
    have hσ_abs : σ.natAbs = 1 := by simpa using hgcd
    have hσ : σ = 1 ∨ σ = -1 := Int.natAbs_eq_iff.mp hσ_abs
    obtain ⟨jB, NB, fB, hjB, _, hfB_ne, hfB0, hBeq⟩ := decompose_rho_zero hσ hB0 hB
    obtain ⟨jU, NU, fU, hjU, _, hfU_ne, hfU0, hUeq⟩ := decompose_rho_zero hσ hU0 hU
    obtain ⟨jV, NV, fV, hjV, _, hfV_ne, hfV0, hVeq⟩ := decompose_rho_zero hσ hV0 hV
    have hjUV : jU = jV := Int.ofNat.inj (hjU.trans hjV.symm)
    subst hjUV
    have hjB_pos : 1 ≤ jB := by
      have : (jB : ℤ) ≠ 0 := by
        rw [hjB]; rcases hσ with rfl | rfl <;> simpa using hdB
      omega
    have extract_ode : ∀ (NW : ℤ) (fW : Polynomial K), fW.coeff 0 ≠ 0 →
        laurentBracket (ofXShiftPoly NB jB fB) (ofXShiftPoly NW jU fW) = 0 →
        (jB : ℤ) * NW = (jU : ℤ) * NB ∧
          Polynomial.C ((jU : ℤ) : K) * fB.derivative * fW =
            Polynomial.C ((jB : ℤ) : K) * fB * fW.derivative := by
      intro NW fW hfW0 hbr0
      rw [laurentBracket_ofXShiftPoly NB NW jB jU fB fW (by omega)] at hbr0
      have hpoly0 : Polynomial.X *
          (Polynomial.C ((jU : ℤ) : K) * fB.derivative * fW -
            Polynomial.C ((jB : ℤ) : K) * fB * fW.derivative) +
          Polynomial.C (((jB : ℤ) * NW - (jU : ℤ) * NB : ℤ) : K) * (fB * fW) = 0 := by
        ext k
        have hc := congrArg (fun R : LaurentPolyY K =>
          R.coeff ((k : ℤ) - (NB + NW + 1), jB + jU - 1)) hbr0
        rw [coeff_ofXShiftPoly, coeff_zero] at hc
        have hcond : jB + jU - 1 = jB + jU - 1 ∧
            0 ≤ ((k : ℤ) - (NB + NW + 1)) + (NB + NW + 1) := ⟨rfl, by omega⟩
        simp only [hcond, and_self, ↓reduceIte] at hc
        have hk : (((k : ℤ) - (NB + NW + 1) + (NB + NW + 1)).toNat) = k := by omega
        rw [hk] at hc
        simpa using hc
      have hc0 : (((jB : ℤ) * NW - (jU : ℤ) * NB : ℤ) : K) * (fB.coeff 0 * fW.coeff 0) = 0 := by
        have h := congrArg (fun q : Polynomial K => q.coeff 0) hpoly0
        simpa [Polynomial.mul_coeff_zero] using h
      have hconst0 : (((jB : ℤ) * NW - (jU : ℤ) * NB : ℤ) : K) = 0 :=
        (mul_eq_zero.mp hc0).resolve_right (mul_ne_zero hfB0 hfW0)
      have hint0 : (jB : ℤ) * NW - (jU : ℤ) * NB = 0 := by exact_mod_cast hconst0
      have hNrel : (jB : ℤ) * NW = (jU : ℤ) * NB := sub_eq_zero.mp hint0
      rw [show (jB : ℤ) * NW - (jU : ℤ) * NB = 0 from hint0, Int.cast_zero, map_zero, zero_mul,
        add_zero] at hpoly0
      have hX_ne : (Polynomial.X : Polynomial K) ≠ 0 := Polynomial.X_ne_zero
      have hsub0 := (mul_eq_zero.mp hpoly0).resolve_left hX_ne
      exact ⟨hNrel, sub_eq_zero.mp hsub0⟩
    rw [hBeq, hUeq] at hBU
    rw [hBeq, hVeq] at hBV
    obtain ⟨hNU, hodeU⟩ := extract_ode NU fU hfU0 hBU
    obtain ⟨hNV, hodeV⟩ := extract_ode NV fV hfV0 hBV
    have hN_eq : NU = NV := mul_left_cancel₀ (show (jB : ℤ) ≠ 0 by omega) (hNU.trans hNV.symm)
    subst hN_eq
    have hcomb : Polynomial.C ((jB : ℤ) : K) * fB *
        (fU.derivative * fV - fU * fV.derivative) = 0 := by
      linear_combination hodeV * fU - hodeU * fV
    have hjBK : (Polynomial.C ((jB : ℤ) : K) : Polynomial K) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (by exact_mod_cast (show (jB : ℤ) ≠ 0 by omega))
    have hwronsk : fU.derivative * fV = fU * fV.derivative :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero hjBK hfB_ne))
    obtain ⟨c, hc_eq⟩ := eq_C_mul_of_derivative_wronskian hfV_ne hwronsk
    have hUV : U = C c * V := by
      rw [hUeq, hVeq, hc_eq]
      apply ext_coeff; intro i j
      rw [coeff_C_mul, coeff_ofXShiftPoly, coeff_ofXShiftPoly]
      split_ifs <;> simp [Polynomial.coeff_C_mul]
    have hc_ne : c ≠ 0 := by
      intro hc0; apply hU0; rw [hUV, hc0, C_zero, zero_mul]
    exact ⟨c, hc_ne, hUV⟩

end HomogeneousLiftAndProportionality

/-! ### 3. Keller Algebraic Independence and Unconditional `[GGV1]` Lemma 2.3 (`Lema Joseph`) -/

section LemaJoseph

variable {K : Type*} [Field K]

/-- Evaluation homomorphism `K[U, V] →+* LaurentPolyY K` sending `X 0 ↦ P` and `X 1 ↦ Q`. -/
noncomputable def evalPQ (P Q : LaurentPolyY K) : MvPolynomial (Fin 2) K →+* LaurentPolyY K :=
  MvPolynomial.eval₂Hom (algebraMap K (LaurentPolyY K)) ![P, Q]

@[simp] theorem evalPQ_C (P Q : LaurentPolyY K) (r : K) :
    evalPQ P Q (MvPolynomial.C r) = C r := by
  unfold evalPQ
  rw [MvPolynomial.eval₂Hom_C]
  rfl

@[simp] theorem evalPQ_X_zero (P Q : LaurentPolyY K) :
    evalPQ P Q (MvPolynomial.X 0) = P := by
  unfold evalPQ
  simp

@[simp] theorem evalPQ_X_one (P Q : LaurentPolyY K) :
    evalPQ P Q (MvPolynomial.X 1) = Q := by
  unfold evalPQ
  simp

theorem evalPQ_mem_adjoin (P Q : LaurentPolyY K) (H : MvPolynomial (Fin 2) K) :
    evalPQ P Q H ∈ Algebra.adjoin K ({P, Q} : Set (LaurentPolyY K)) := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [evalPQ_C]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin K ({P, Q} : Set (LaurentPolyY K))) c
  | add H₁ H₂ ih₁ ih₂ =>
    rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
  | mul_X H i ih =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ ih ?_
    fin_cases i
    · dsimp; rw [evalPQ_X_zero]; exact Algebra.subset_adjoin (by simp)
    · dsimp; rw [evalPQ_X_one]; exact Algebra.subset_adjoin (by simp)

theorem isPolynomialSupport_evalPQ {P Q : LaurentPolyY K}
    (hP : IsPolynomialSupport P) (hQ : IsPolynomialSupport Q) (H : MvPolynomial (Fin 2) K) :
    IsPolynomialSupport (evalPQ P Q H) := by
  have hmul_supp : ∀ {A B : LaurentPolyY K},
      IsPolynomialSupport A → IsPolynomialSupport B → IsPolynomialSupport (A * B) := by
    intro A B hA hB r hr
    obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hr
    exact add_nonneg (hA p hp) (hB q hq)
  have hadd_supp : ∀ {A B : LaurentPolyY K},
      IsPolynomialSupport A → IsPolynomialSupport B → IsPolynomialSupport (A + B) := by
    intro A B hA hB r hr
    rcases Finset.mem_union.mp (Finsupp.support_add hr) with hrA | hrB
    · exact hA r hrA
    · exact hB r hrB
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [evalPQ_C]
    intro p hp
    have hc := Finsupp.mem_support_iff.mp hp
    rw [C_eq_monom, coeff_monom] at hc
    by_cases heq : ((0 : ℤ), (0 : ℕ)) = p
    · rw [← heq]
    · simp only [heq, ↓reduceIte] at hc; exact absurd rfl hc
  | add H₁ H₂ ih₁ ih₂ =>
    rw [map_add]; exact hadd_supp ih₁ ih₂
  | mul_X H i ih =>
    rw [map_mul]
    fin_cases i
    · dsimp; rw [evalPQ_X_zero]; exact hmul_supp ih hP
    · dsimp; rw [evalPQ_X_one]; exact hmul_supp ih hQ

theorem laurentBracket_evalPQ_right (P Q : LaurentPolyY K) (H : MvPolynomial (Fin 2) K) :
    laurentBracket (evalPQ P Q H) Q =
      evalPQ P Q (MvPolynomial.pderiv 0 H) * laurentBracket P Q := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [evalPQ_C, MvPolynomial.pderiv_C, map_zero, zero_mul, laurentBracket_C_left]
  | add H₁ H₂ ih₁ ih₂ =>
    rw [map_add, laurentBracket_add_left, ih₁, ih₂, map_add, map_add, add_mul]
  | mul_X H i ih =>
    rw [map_mul, laurentBracket_mul_left, Derivation.leibniz]
    fin_cases i
    · dsimp
      rw [evalPQ_X_zero, ih, MvPolynomial.pderiv_X_self]
      simp only [map_add, map_mul, map_one, evalPQ_X_zero]
      ring
    · dsimp
      have h01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      rw [evalPQ_X_one, laurentBracket_self, mul_zero, zero_add, ih, h01]
      simp only [mul_zero, zero_add, map_mul, evalPQ_X_one]
      ring

theorem laurentBracket_evalPQ_left (P Q : LaurentPolyY K) (H : MvPolynomial (Fin 2) K) :
    laurentBracket P (evalPQ P Q H) =
      evalPQ P Q (MvPolynomial.pderiv 1 H) * laurentBracket P Q := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [evalPQ_C, MvPolynomial.pderiv_C, map_zero, zero_mul, laurentBracket_C_right]
  | add H₁ H₂ ih₁ ih₂ =>
    rw [map_add, laurentBracket_add_right, ih₁, ih₂, map_add, map_add, add_mul]
  | mul_X H i ih =>
    rw [map_mul, laurentBracket_mul_right, Derivation.leibniz]
    fin_cases i
    · dsimp
      have h10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = 0 :=
        MvPolynomial.pderiv_X_of_ne (by decide)
      rw [evalPQ_X_zero, laurentBracket_self, mul_zero, zero_add, ih, h10]
      simp only [mul_zero, zero_add, map_mul, evalPQ_X_zero]
      ring
    · dsimp
      rw [evalPQ_X_one, ih, MvPolynomial.pderiv_X_self]
      simp only [map_add, map_mul, map_one, evalPQ_X_one]
      ring

private theorem totalDegree_pderiv_lt {i : Fin 2} {H : MvPolynomial (Fin 2) K}
    (hderiv : MvPolynomial.pderiv i H ≠ 0) :
    (MvPolynomial.pderiv i H).totalDegree < H.totalDegree := by
  have hpos : 0 < H.totalDegree := by
    by_contra h0
    have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h0)
    rw [hconst, MvPolynomial.pderiv_C] at hderiv
    exact hderiv rfl
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hpos]
  intro d hd
  have hcoeff_ne : (MvPolynomial.pderiv i H).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_pderiv] at hcoeff_ne
  have hd_up : d + Finsupp.single i 1 ∈ H.support :=
    MvPolynomial.mem_support_iff.mpr fun h0 => hcoeff_ne (by simp [h0])
  have hle : ((d + Finsupp.single i 1).sum fun _ k => k) ≤ H.totalDegree :=
    MvPolynomial.le_totalDegree hd_up
  have hsum_d : (d.sum fun _ k => k) = d 0 + d 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp [Fin.sum_univ_two]
  have hsum_up : ((d + Finsupp.single i 1).sum fun _ k => k) = d 0 + d 1 + 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    fin_cases i <;> simp [Fin.sum_univ_two] <;> omega
  omega

/-- **Algebraic independence of Laurent Keller pairs**: if `[P, Q] = C c` with `c ≠ 0` in
`LaurentPolyY K` over a characteristic-zero field `K`, then `evalPQ P Q` is injective. -/
theorem evalPQ_injective_of_laurentKeller [CharZero K] {P Q : LaurentPolyY K} {c : K} (hc : c ≠ 0)
    (hPQ : laurentBracket P Q = C c) :
    Function.Injective (evalPQ P Q) := by
  have hC_ne : (C c : LaurentPolyY K) ≠ 0 := by
    intro h0
    have := congrArg (fun R : LaurentPolyY K => R.coeff (0, 0)) h0
    simp [C_eq_monom] at this
    exact hc this
  suffices ∀ (n : ℕ) (H : MvPolynomial (Fin 2) K), H.totalDegree ≤ n → evalPQ P Q H = 0 → H = 0 by
    intro H₁ H₂ h12
    have h0 : evalPQ P Q (H₁ - H₂) = 0 := by rw [map_sub, h12, sub_self]
    exact sub_eq_zero.mp (this _ _ le_rfl h0)
  intro n
  induction n with
  | zero =>
    intro H hdeg0 hev0
    have hconst : H = MvPolynomial.C (H.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg0)
    rw [hconst] at hev0 ⊢
    rw [evalPQ_C] at hev0
    have hc0 := congrArg (fun R : LaurentPolyY K => R.coeff (0, 0)) hev0
    simp [C_eq_monom] at hc0
    rw [hc0, map_zero]
  | succ n ih =>
    intro H hdeg hev0
    have hp0 : MvPolynomial.pderiv 0 H = 0 := by
      by_contra hne
      have hbr := laurentBracket_evalPQ_right P Q H
      rw [hev0, laurentBracket_zero_left, hPQ] at hbr
      have hev_d0 : evalPQ P Q (MvPolynomial.pderiv 0 H) = 0 :=
        (mul_eq_zero.mp hbr.symm).resolve_right hC_ne
      have hlt := totalDegree_pderiv_lt hne
      exact hne (ih _ (by omega) hev_d0)
    have hp1 : MvPolynomial.pderiv 1 H = 0 := by
      by_contra hne
      have hbr := laurentBracket_evalPQ_left P Q H
      rw [hev0, laurentBracket_zero_right, hPQ] at hbr
      have hev_d1 : evalPQ P Q (MvPolynomial.pderiv 1 H) = 0 :=
        (mul_eq_zero.mp hbr.symm).resolve_right hC_ne
      have hlt := totalDegree_pderiv_lt hne
      exact hne (ih _ (by omega) hev_d1)
    have hconst : H = MvPolynomial.C (H.coeff 0) := by
      apply MvPolynomial.ext
      intro d
      by_cases hd0 : d = 0
      · subst hd0; simp
      · rw [MvPolynomial.coeff_C]
        have h0d : 0 ≠ d := Ne.symm hd0
        simp only [h0d, ↓reduceIte]
        have hne_coord : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hd0
          apply Finsupp.ext; intro i; fin_cases i <;> simp [hall.1, hall.2]
        rcases hne_coord with h0 | h1
        · let d' : Fin 2 →₀ ℕ := d - Finsupp.single 0 1
          have hc0 : (MvPolynomial.pderiv (0 : Fin 2) H).coeff d' = 0 := by rw [hp0]; rfl
          rw [MvPolynomial.coeff_pderiv] at hc0
          have hd_eq : d' + Finsupp.single (0 : Fin 2) 1 = d := by
            apply Finsupp.ext; intro i; fin_cases i
            · simp [d']; omega
            · simp [d']
          have hnat : (d' 0 : K) + 1 ≠ 0 := by exact_mod_cast (show d' 0 + 1 ≠ 0 by omega)
          rw [hd_eq] at hc0
          exact (mul_eq_zero.mp hc0).resolve_right hnat
        · let d' : Fin 2 →₀ ℕ := d - Finsupp.single 1 1
          have hc1 : (MvPolynomial.pderiv (1 : Fin 2) H).coeff d' = 0 := by rw [hp1]; rfl
          rw [MvPolynomial.coeff_pderiv] at hc1
          have hd_eq : d' + Finsupp.single (1 : Fin 2) 1 = d := by
            apply Finsupp.ext; intro i; fin_cases i
            · simp [d']
            · simp [d']; omega
          have hnat : (d' 1 : K) + 1 ≠ 0 := by exact_mod_cast (show d' 1 + 1 ≠ 0 by omega)
          rw [hd_eq] at hc1
          exact (mul_eq_zero.mp hc1).resolve_right hnat
    exact ih H (by rw [hconst, MvPolynomial.totalDegree_C]; exact Nat.zero_le n) hev0

private theorem iteratedCommutator_evalPQ {P Q : LaurentPolyY K} {c : K}
    (hPQ : laurentBracket P Q = C c) (H : MvPolynomial (Fin 2) K) :
    ∀ n : ℕ, iteratedCommutator P n (evalPQ P Q H) =
      C ((-c) ^ n) * evalPQ P Q ((MvPolynomial.pderiv (1 : Fin 2))^[n] H) := by
  intro n
  induction n with
  | zero => simp [iteratedCommutator]
  | succ n ih =>
    simp only [iteratedCommutator, Function.iterate_succ_apply']
    rw [ih, laurentBracket_C_mul_left, laurentBracket_skew, laurentBracket_evalPQ_left, hPQ]
    have hC : C ((-c) ^ (n + 1)) = C ((-c) ^ n) * (-C c) := by
      rw [pow_succ, C_mul]
      congr 1
      apply ext_coeff; intro i j
      rw [C_eq_monom, C_eq_monom, coeff_neg, coeff_monom, coeff_monom]
      split_ifs <;> ring
    rw [hC]; ring

private theorem iterate_pderiv_one_eq_zero (H : MvPolynomial (Fin 2) K) :
    ∃ N : ℕ, (MvPolynomial.pderiv (1 : Fin 2))^[N] H = 0 := by
  refine ⟨H.totalDegree + 1, ?_⟩
  suffices ∀ (k : ℕ) (F : MvPolynomial (Fin 2) K),
      (∀ d ∈ F.support, d 1 < k) → (MvPolynomial.pderiv (1 : Fin 2))^[k] F = 0 by
    refine this (H.totalDegree + 1) H fun d hd => ?_
    have hle : (d.sum fun _ m => m) ≤ H.totalDegree := MvPolynomial.le_totalDegree hd
    have hsum : (d.sum fun _ m => m) = d 0 + d 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp [Fin.sum_univ_two]
    omega
  intro k
  induction k with
  | zero =>
    intro F hF
    apply MvPolynomial.ext; intro d
    by_contra hne
    exact Nat.not_lt_zero _ (hF d (MvPolynomial.mem_support_iff.mpr hne))
  | succ k ih =>
    intro F hF
    rw [Function.iterate_succ_apply]
    refine ih (MvPolynomial.pderiv (1 : Fin 2) F) fun d hd => ?_
    have hc := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_pderiv] at hc
    have hup : d + Finsupp.single (1 : Fin 2) 1 ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr fun h0 => hc (by simp [h0])
    have hlt := hF _ hup
    simp at hlt
    omega

private theorem weight_bounds_of_pow (ρ σ : ℤ) (P : LaurentPolyY K) :
    ∀ (k t : ℕ), k ≤ t → ∀ p ∈ (P ^ k).coeff.support,
      (min 0 (minWeight ρ σ P)) * (t : ℤ) ≤ weight ρ σ p ∧
        weight ρ σ p ≤ (max 0 (vWeight ρ σ P)) * (t : ℤ) := by
  have hpow : ∀ (k : ℕ), ∀ p ∈ (P ^ k).coeff.support,
      (k : ℤ) * min 0 (minWeight ρ σ P) ≤ weight ρ σ p ∧
        weight ρ σ p ≤ (k : ℤ) * max 0 (vWeight ρ σ P) := by
    intro k
    induction k with
    | zero =>
      intro p hp
      rw [pow_zero, one_eq_monom] at hp
      have hc := Finsupp.mem_support_iff.mp hp
      rw [coeff_monom] at hc
      have heq : ((0 : ℤ), (0 : ℕ)) = p := by by_contra hne; simp [hne] at hc
      rw [← heq]; simp [weight]
    | succ k ih =>
      intro r hr
      rw [pow_succ] at hr
      obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hr
      rw [weight_add]
      have ⟨hl1, hu1⟩ := ih p hp
      have hl2 : min 0 (minWeight ρ σ P) ≤ weight ρ σ q :=
        le_trans (min_le_right _ _) (minWeight_le_weight hq)
      have hu2 : weight ρ σ q ≤ max 0 (vWeight ρ σ P) :=
        le_trans (weight_le_vWeight hq) (le_max_right _ _)
      push_cast
      exact ⟨by linarith, by linarith⟩
  intro k t hkt p hp
  obtain ⟨hl, hu⟩ := hpow k p hp
  have hleZ : (k : ℤ) ≤ (t : ℤ) := by exact_mod_cast hkt
  have hmin_nonpos : min 0 (minWeight ρ σ P) ≤ 0 := min_le_left _ _
  have hmax_nonneg : 0 ≤ max 0 (vWeight ρ σ P) := le_max_left _ _
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonpos_right hleZ hmin_nonpos
    linarith
  · have := mul_le_mul_of_nonneg_right hleZ hmax_nonneg
    linarith

/-- **Unconditional `[GGV1]` Lemma 2.3 (`\label{Lema Joseph}`)** in `LaurentPolyY K`: for any
direction `(ρ, σ)` with `gcd(ρ, σ) = 1` and any Laurent Keller pair `[P, Q] = C c` (`c ≠ 0`) with
`v_{ρ,σ}(P) ≠ 0`, there exists `H₀ : MvPolynomial (Fin 2) K` such that `G₀ := evalPQ P Q H₀`
(`G₀ ∈ K[P, Q] \ {0}`) satisfies `[ℓ_{ρ,σ}(G₀), ℓ_{ρ,σ}(P)] ≠ 0`,
`[[ℓ_{ρ,σ}(G₀), ℓ_{ρ,σ}(P)], ℓ_{ρ,σ}(P)] = 0`, and `[ℓ_{ρ,σ}(G_i), ℓ_{ρ,σ}(P)] = 0` for all
`i ≥ 1` where `G_i = iteratedCommutator P i G₀`. -/
theorem laurent_joseph_commutator_lemma [CharZero K] {ρ σ : ℤ} (hgcd : Int.gcd ρ σ = 1)
    {P Q : LaurentPolyY K} {c : K} (hc : c ≠ 0)
    (hPQ : laurentBracket P Q = C c) (hvP : vWeight ρ σ P ≠ 0) :
    ∃ H₀ : MvPolynomial (Fin 2) K,
      let G₀ := evalPQ P Q H₀
      G₀ ≠ 0 ∧
      laurentBracket (leadForm ρ σ G₀) (leadForm ρ σ P) ≠ 0 ∧
      laurentBracket (laurentBracket (leadForm ρ σ G₀) (leadForm ρ σ P)) (leadForm ρ σ P) = 0 ∧
      ∀ i : ℕ, 1 ≤ i →
        laurentBracket (leadForm ρ σ (iteratedCommutator P i G₀)) (leadForm ρ σ P) = 0 := by
  have hP0 : P ≠ 0 := by
    intro h0; subst h0; apply hvP; unfold vWeight; simp
  have hinj := evalPQ_injective_of_laurentKeller hc hPQ
  -- Step 1: Prove `∃ H, [ℓ(evalPQ P Q H), ℓ(P)] ≠ 0` by finite top-weight peeling.
  have hexists_noncomm : ∃ H : MvPolynomial (Fin 2) K,
      laurentBracket (leadForm ρ σ (evalPQ P Q H)) (leadForm ρ σ P) ≠ 0 := by
    by_contra hall_comm
    push Not at hall_comm
    let m₀ : ℤ := min 0 (minWeight ρ σ P) + min 0 (minWeight ρ σ Q)
    let M₀ : ℤ := max 0 (vWeight ρ σ P) + max 0 (vWeight ρ σ Q)
    have hm₀_nonpos : m₀ ≤ 0 := add_nonpos (min_le_left _ _) (min_le_left _ _)
    have hM₀_nonneg : 0 ≤ M₀ := add_nonneg (le_max_left _ _) (le_max_left _ _)
    let D : ℕ := (M₀ - m₀).toNat
    have hDZ : (D : ℤ) = M₀ - m₀ := Int.toNat_of_nonneg (by linarith)
    let t : ℕ := D + 1
    let box : Finset (ℕ × ℕ) := Finset.range (t + 1) ×ˢ Finset.range (t + 1)
    let suppIn (A : Finset (ℕ × ℕ)) (H : MvPolynomial (Fin 2) K) : Prop :=
      ∀ d ∈ H.support, (d 0, d 1) ∈ A
    have eval_box_bounds : ∀ {H : MvPolynomial (Fin 2) K}, suppIn box H →
        ∀ r ∈ (evalPQ P Q H).coeff.support,
          m₀ * (t : ℤ) ≤ weight ρ σ r ∧ weight ρ σ r ≤ M₀ * (t : ℤ) := by
      intro H hH r hr
      have hH_sum : evalPQ P Q H =
          ∑ d ∈ H.support, C (H.coeff d) * (P ^ (d 0) * Q ^ (d 1)) := by
        conv_lhs => rw [H.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold evalPQ
        rw [MvPolynomial.eval₂Hom_monomial]
        have hprod : d.prod (fun i k => (![P, Q] : Fin 2 → LaurentPolyY K) i ^ k) =
            P ^ (d 0) * Q ^ (d 1) := by
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support)]
          · simp [Fin.prod_univ_two]
          · intro i _; simp
        rw [hprod]; rfl
      have hrc : (evalPQ P Q H).coeff r ≠ 0 := Finsupp.mem_support_iff.mp hr
      rw [hH_sum, coeff_sum] at hrc
      obtain ⟨d, hd, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrc
      rw [coeff_C_mul] at hdne
      have hr_mul : r ∈ (P ^ (d 0) * Q ^ (d 1)).coeff.support :=
        Finsupp.mem_support_iff.mpr (fun h0 => hdne (by rw [h0, mul_zero]))
      obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hr_mul
      have hd_box := Finset.mem_product.mp (hH d hd)
      have hd0 : d 0 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_box.1)
      have hd1 : d 1 ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_box.2)
      obtain ⟨hlP, huP⟩ := weight_bounds_of_pow ρ σ P (d 0) t hd0 p hp
      obtain ⟨hlQ, huQ⟩ := weight_bounds_of_pow ρ σ Q (d 1) t hd1 q hq
      rw [weight_add]
      dsimp [m₀, M₀]
      exact ⟨by linarith, by linarith⟩
    -- Inductive top-weight peeling over subsets `A ⊆ box`.
    have peel : ∀ (n : ℕ) (A : Finset (ℕ × ℕ)), A ⊆ box → n < A.card →
        ∃ H : MvPolynomial (Fin 2) K, H ≠ 0 ∧ suppIn A H ∧
          vWeight ρ σ (evalPQ P Q H) ≤ M₀ * (t : ℤ) - (n : ℤ) := by
      intro n
      induction n with
      | zero =>
        intro A hAsub hcard
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard
        let H : MvPolynomial (Fin 2) K := monomXY a.1 a.2 1
        have hHne : H ≠ 0 := by
          intro h0
          have hc := congrArg (fun R => coeffXY R a.1 a.2) h0
          simp [H, coeffXY, monomXY] at hc
        have hsupp : suppIn A H := by
          intro d hd
          have hc := MvPolynomial.mem_support_iff.mp hd
          dsimp [H, monomXY] at hc
          rw [MvPolynomial.coeff_monomial] at hc
          have hdeq : xyExp a.1 a.2 = d := by by_contra hne; simp [hne] at hc
          rw [← hdeq]; simpa using ha
        have hz_ne : evalPQ P Q H ≠ 0 := fun h0 => hHne (hinj (by simpa using h0))
        refine ⟨H, hHne, hsupp, ?_⟩
        simp only [Nat.cast_zero, sub_zero]
        exact vWeight_le_of_bound hz_ne fun r hr => (eval_box_bounds (fun d hd => hAsub (hsupp d hd)) r hr).2
      | succ n ih =>
        intro A hAsub hcard
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
        let A₁ := A.erase a₀
        have hA₁_sub : A₁ ⊆ box := Finset.Subset.trans (Finset.erase_subset _ _) hAsub
        have hA₁_card : n < A₁.card := by
          rw [Finset.card_erase_of_mem ha₀]; omega
        obtain ⟨H₁, hH₁_ne, hH₁_supp, hH₁_v⟩ := ih A₁ hA₁_sub hA₁_card
        by_cases hlt₁ : vWeight ρ σ (evalPQ P Q H₁) ≤ M₀ * (t : ℤ) - ((n + 1 : ℕ) : ℤ)
        · exact ⟨H₁, hH₁_ne, fun d hd => Finset.mem_of_mem_erase (hH₁_supp d hd), hlt₁⟩
        · push Not at hlt₁
          have hv₁_eq : vWeight ρ σ (evalPQ P Q H₁) = M₀ * (t : ℤ) - (n : ℤ) := by
            push_cast at hlt₁; omega
          obtain ⟨d₁, hd₁⟩ := MvPolynomial.support_nonempty.mpr hH₁_ne
          let a₁ : ℕ × ℕ := (d₁ 0, d₁ 1)
          have ha₁_memA₁ : a₁ ∈ A₁ := hH₁_supp d₁ hd₁
          have ha₁_memA : a₁ ∈ A := Finset.mem_of_mem_erase ha₁_memA₁
          let A₂ := A.erase a₁
          have hA₂_sub : A₂ ⊆ box := Finset.Subset.trans (Finset.erase_subset _ _) hAsub
          have hA₂_card : n < A₂.card := by
            rw [Finset.card_erase_of_mem ha₁_memA]; omega
          obtain ⟨H₂, hH₂_ne, hH₂_supp, hH₂_v⟩ := ih A₂ hA₂_sub hA₂_card
          by_cases hlt₂ : vWeight ρ σ (evalPQ P Q H₂) ≤ M₀ * (t : ℤ) - ((n + 1 : ℕ) : ℤ)
          · exact ⟨H₂, hH₂_ne, fun d hd => Finset.mem_of_mem_erase (hH₂_supp d hd), hlt₂⟩
          · push Not at hlt₂
            have hv₂_eq : vWeight ρ σ (evalPQ P Q H₂) = M₀ * (t : ℤ) - (n : ℤ) := by
              push_cast at hlt₂; omega
            let z₁ := evalPQ P Q H₁
            let z₂ := evalPQ P Q H₂
            have hz₁_ne : z₁ ≠ 0 := fun h0 => hH₁_ne (hinj (by simpa [z₁] using h0))
            have hz₂_ne : z₂ ≠ 0 := fun h0 => hH₂_ne (hinj (by simpa [z₂] using h0))
            have hLP_ne : leadForm ρ σ P ≠ 0 := leadForm_ne_zero ρ σ hP0
            have hLz₁_ne : leadForm ρ σ z₁ ≠ 0 := leadForm_ne_zero ρ σ hz₁_ne
            have hLz₂_ne : leadForm ρ σ z₂ ≠ 0 := leadForm_ne_zero ρ σ hz₂_ne
            have hcomm₁ : laurentBracket (leadForm ρ σ P) (leadForm ρ σ z₁) = 0 := by
              rw [laurentBracket_skew, hall_comm H₁, neg_zero]
            have hcomm₂ : laurentBracket (leadForm ρ σ P) (leadForm ρ σ z₂) = 0 := by
              rw [laurentBracket_skew, hall_comm H₂, neg_zero]
            have hLz₁_hom : IsWeightedHomog ρ σ (M₀ * (t : ℤ) - (n : ℤ)) (leadForm ρ σ z₁) := by
              rw [← hv₁_eq]; exact leadForm_isWeightedHomog ρ σ z₁
            have hLz₂_hom : IsWeightedHomog ρ σ (M₀ * (t : ℤ) - (n : ℤ)) (leadForm ρ σ z₂) := by
              rw [← hv₂_eq]; exact leadForm_isWeightedHomog ρ σ z₂
            obtain ⟨lam, -, hlam_eq⟩ := laurent_equal_weight_commutation_proportional
              hgcd hvP hLP_ne hLz₁_ne hLz₂_ne (leadForm_isWeightedHomog ρ σ P)
              hLz₁_hom hLz₂_hom hcomm₁ hcomm₂
            let H : MvPolynomial (Fin 2) K := H₁ - MvPolynomial.C lam * H₂
            have hH_ne : H ≠ 0 := by
              intro h0
              have hc : H.coeff d₁ = 0 := by rw [h0]; rfl
              simp only [H, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul] at hc
              have hc₂ : H₂.coeff d₁ = 0 := by
                by_contra hne2
                have hmem2 := hH₂_supp d₁ (MvPolynomial.mem_support_iff.mpr hne2)
                exact (Finset.notMem_erase a₁ A) hmem2
              rw [hc₂, mul_zero, sub_zero] at hc
              exact (MvPolynomial.mem_support_iff.mp hd₁) hc
            have hH_supp : suppIn A H := by
              intro d hd
              have hcd : H₁.coeff d - lam * H₂.coeff d ≠ 0 := by
                have := MvPolynomial.mem_support_iff.mp hd
                simpa [H, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul] using this
              by_cases hd1 : H₁.coeff d ≠ 0
              · exact Finset.mem_of_mem_erase (hH₁_supp d (MvPolynomial.mem_support_iff.mpr hd1))
              · push Not at hd1
                have hd2 : H₂.coeff d ≠ 0 := fun h0 => hcd (by simp [hd1, h0])
                exact Finset.mem_of_mem_erase (hH₂_supp d (MvPolynomial.mem_support_iff.mpr hd2))
            have hz_ne : evalPQ P Q H ≠ 0 := fun h0 => hH_ne (hinj (by simpa using h0))
            have hz_eq : evalPQ P Q H = z₁ - C lam * z₂ := by
              dsimp [H, z₁, z₂]; rw [map_sub, map_mul, evalPQ_C]
            refine ⟨H, hH_ne, hH_supp, ?_⟩
            refine vWeight_le_of_bound hz_ne fun r hr => ?_
            rw [hz_eq] at hr
            have hrc : (z₁ - C lam * z₂).coeff r ≠ 0 := Finsupp.mem_support_iff.mp hr
            have hle_beta : weight ρ σ r ≤ M₀ * (t : ℤ) - (n : ℤ) := by
              have hrc' : z₁.coeff r - lam * z₂.coeff r ≠ 0 := by
                rwa [coeff_sub, coeff_C_mul] at hrc
              by_cases hr1 : z₁.coeff r ≠ 0
              · exact hv₁_eq ▸ weight_le_vWeight (Finsupp.mem_support_iff.mpr hr1)
              · push Not at hr1
                have hr2 : z₂.coeff r ≠ 0 := fun h0 => hrc' (by simp [hr1, h0])
                exact hv₂_eq ▸ weight_le_vWeight (Finsupp.mem_support_iff.mpr hr2)
            have hne_beta : weight ρ σ r ≠ M₀ * (t : ℤ) - (n : ℤ) := by
              intro hw_eq
              have htop0 : (homogPart ρ σ (M₀ * (t : ℤ) - (n : ℤ)) (z₁ - C lam * z₂)).coeff r = 0 := by
                rw [homogPart_sub]
                have hp1 : homogPart ρ σ (M₀ * (t : ℤ) - (n : ℤ)) z₁ = leadForm ρ σ z₁ := by
                  unfold leadForm; rw [hv₁_eq]
                have hp2 : homogPart ρ σ (M₀ * (t : ℤ) - (n : ℤ)) (C lam * z₂) =
                    C lam * leadForm ρ σ z₂ := by
                  apply ext_coeff; intro i j
                  rw [coeff_homogPart, coeff_C_mul, coeff_C_mul, coeff_leadForm, hv₂_eq]
                  split_ifs <;> ring
                rw [hp1, hp2, hlam_eq, sub_self, coeff_zero]
              rw [coeff_homogPart] at htop0
              simp only [hw_eq, ↓reduceIte] at htop0
              exact hrc htop0
            omega
    let n_big : ℕ := D * t + 1
    have hbox_card : box.card = (t + 1) * (t + 1) := by
      simp [box, Finset.card_product]
    have hn_lt : n_big < box.card := by
      rw [hbox_card]; dsimp [n_big, t]; nlinarith
    obtain ⟨H_bad, hH_bad_ne, hH_bad_supp, hH_bad_v⟩ := peel n_big box (Finset.Subset.refl _) hn_lt
    have hz_bad_ne : evalPQ P Q H_bad ≠ 0 := fun h0 => hH_bad_ne (hinj (by simpa using h0))
    obtain ⟨r₀, hr₀, hwr₀⟩ := exists_mem_support_weight_eq_vWeight ρ σ hz_bad_ne
    have hlo : m₀ * (t : ℤ) ≤ vWeight ρ σ (evalPQ P Q H_bad) :=
      hwr₀ ▸ (eval_box_bounds hH_bad_supp r₀ hr₀).1
    have hhi : M₀ * (t : ℤ) - (n_big : ℤ) = m₀ * (t : ℤ) - 1 := by
      dsimp [n_big]; rw [hDZ]; ring
    linarith
  -- Step 2: Take the last index `j` where `[ℓ(H_j), ℓ(P)] ≠ 0` along the terminating sequence.
  obtain ⟨H, hH_nc⟩ := hexists_noncomm
  obtain ⟨N, hN_zero⟩ := iterate_pderiv_one_eq_zero H
  let seq (k : ℕ) : LaurentPolyY K := iteratedCommutator P k (evalPQ P Q H)
  have hseq_N : seq N = 0 := by
    dsimp [seq]
    rw [iteratedCommutator_evalPQ hPQ H N, hN_zero, map_zero, mul_zero]
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0] at hseq_N
    dsimp [seq, iteratedCommutator] at hseq_N
    rw [hseq_N] at hH_nc
    have hL0 : leadForm ρ σ (0 : LaurentPolyY K) = 0 := by
      apply ext_coeff; intro i j; simp [coeff_leadForm]
    rw [hL0, laurentBracket_zero_left] at hH_nc
    exact hH_nc rfl
  -- Find maximum `j < N` with `[ℓ(seq j), ℓ(P)] ≠ 0`.
  let good : Finset ℕ := (Finset.range N).filter
    (fun k => laurentBracket (leadForm ρ σ (seq k)) (leadForm ρ σ P) ≠ 0)
  have h0_mem : 0 ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hH_nc⟩
  let j : ℕ := good.max' ⟨0, h0_mem⟩
  have hj_mem : j ∈ good := Finset.max'_mem good ⟨0, h0_mem⟩
  have hj_nc : laurentBracket (leadForm ρ σ (seq j)) (leadForm ρ σ P) ≠ 0 :=
    (Finset.mem_filter.mp hj_mem).2
  have hnext_comm : ∀ m : ℕ, j < m →
      laurentBracket (leadForm ρ σ (seq m)) (leadForm ρ σ P) = 0 := by
    intro m hm
    by_cases hmN : m < N
    · by_contra hne
      have hm_good : m ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmN, hne⟩
      have hle : m ≤ j := Finset.le_max' good m hm_good
      omega
    · have hseq_m0 : seq m = 0 := by
        have hiter : ∀ d : ℕ, seq (N + d) = 0 := by
          intro d
          induction d with
          | zero => simpa using hseq_N
          | succ d ih =>
            change laurentBracket (seq (N + d)) P = 0
            rw [ih, laurentBracket_zero_left]
        simpa [show N + (m - N) = m by omega] using hiter (m - N)
      rw [hseq_m0]
      have hL0 : leadForm ρ σ (0 : LaurentPolyY K) = 0 := by
        apply ext_coeff; intro i j; simp [coeff_leadForm]
      rw [hL0, laurentBracket_zero_left]
  -- Express `seq j` as `evalPQ P Q H₀` for an explicit `H₀ ∈ K[U, V]`.
  let H₀ : MvPolynomial (Fin 2) K :=
    MvPolynomial.C ((-c) ^ j) * ((MvPolynomial.pderiv (1 : Fin 2))^[j] H)
  have hG₀_eq : evalPQ P Q H₀ = seq j := by
    dsimp [H₀, seq]
    rw [map_mul, evalPQ_C, iteratedCommutator_evalPQ hPQ H j]
  refine ⟨H₀, ?_⟩
  dsimp only
  rw [hG₀_eq]
  have hseqj_ne : seq j ≠ 0 := by
    intro h0; rw [h0] at hj_nc
    have hL0 : leadForm ρ σ (0 : LaurentPolyY K) = 0 := by
      apply ext_coeff; intro i j; simp [coeff_leadForm]
    rw [hL0, laurentBracket_zero_left] at hj_nc
    exact hj_nc rfl
  have hlead_step : leadForm ρ σ (seq (j + 1)) =
      laurentBracket (leadForm ρ σ (seq j)) (leadForm ρ σ P) :=
    (leadForm_laurentBracket_of_ne_zero hj_nc).2.2
  have hiter_shift : ∀ i : ℕ, iteratedCommutator P i (seq j) = seq (j + i) := by
    intro i
    induction i with
    | zero => simp [iteratedCommutator]
    | succ i ih =>
      simp only [iteratedCommutator, ih, Nat.add_succ]
      rfl
  refine ⟨hseqj_ne, hj_nc, ?_, ?_⟩
  · rw [← hlead_step]
    exact hnext_comm (j + 1) (by omega)
  · intro i hi
    rw [hiter_shift i]
    exact hnext_comm (j + i) (by omega)

end LemaJoseph

/-! ### 4. Homogeneous Joseph (1975) Lemma 2.2, Polynomial Preservation, and Sharpness -/

section HomogeneousJoseph

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem minXExp_mul {U V : LaurentPolyY K} (hU : U ≠ 0) (hV : V ≠ 0) :
    minXExp (U * V) = minXExp U + minXExp V := by
  have hUV : U * V ≠ 0 := mul_ne_zero hU hV
  apply le_antisymm
  · have hneU : (U.coeff.support.filter (fun p => p.1 = minXExp U)).Nonempty := by
      obtain ⟨p, hp, hpeq⟩ := exists_mem_support_minXExp hU
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpeq⟩⟩
    have hneV : (V.coeff.support.filter (fun q => q.1 = minXExp V)).Nonempty := by
      obtain ⟨q, hq, hqeq⟩ := exists_mem_support_minXExp hV
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqeq⟩⟩
    obtain ⟨p₀, hp₀f, hp₀min⟩ := Finset.exists_min_image _ Prod.snd hneU
    obtain ⟨q₀, hq₀f, hq₀min⟩ := Finset.exists_min_image _ Prod.snd hneV
    have ⟨hp₀, hp₀x⟩ := Finset.mem_filter.mp hp₀f
    have ⟨hq₀, _⟩ := Finset.mem_filter.mp hq₀f
    have hcoeff_ne : (U * V).coeff (p₀.1 + q₀.1, p₀.2 + q₀.2) ≠ 0 := by
      have hmul : U * V = ∑ p ∈ U.coeff.support, ∑ q ∈ V.coeff.support,
          monom (p.1 + q.1) (p.2 + q.2) (U.coeff p * V.coeff q) := by
        conv_lhs => rw [eq_sum_support U, eq_sum_support V]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => monom_mul_monom _ _ _ _ _ _
      rw [hmul, coeff_sum, Finset.sum_eq_single p₀]
      · rw [coeff_sum, Finset.sum_eq_single q₀]
        · rw [coeff_monom_same]
          exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₀) (Finsupp.mem_support_iff.mp hq₀)
        · intro q hq hqq₀
          have hne_pt : (p₀.1 + q.1, p₀.2 + q.2) ≠ (p₀.1 + q₀.1, p₀.2 + q₀.2) := by
            intro heq
            exact hqq₀ (Prod.ext (by have := (Prod.mk.inj heq).1; omega)
              (by have := (Prod.mk.inj heq).2; omega))
          simp [coeff_monom, hne_pt]
        · intro hn; exact absurd hq₀ hn
      · intro p hp hpp₀
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hne_pt : (p.1 + q.1, p.2 + q.2) ≠ (p₀.1 + q₀.1, p₀.2 + q₀.2) := by
          intro heq
          have h1 := (Prod.mk.inj heq).1
          have h2 := (Prod.mk.inj heq).2
          have hpx : minXExp U ≤ p.1 := minXExp_le hp
          have hqx : minXExp V ≤ q.1 := minXExp_le hq
          have hp_eq : p.1 = minXExp U := by linarith
          have hq_eq : q.1 = minXExp V := by linarith
          have hpy : p₀.2 ≤ p.2 := hp₀min p (Finset.mem_filter.mpr ⟨hp, hp_eq⟩)
          have hqy : q₀.2 ≤ q.2 := hq₀min q (Finset.mem_filter.mpr ⟨hq, hq_eq⟩)
          exact hpp₀ (Prod.ext (hp_eq.trans hp₀x.symm) (by omega))
        simp [coeff_monom, hne_pt]
      · intro hn; exact absurd hp₀ hn
    have hle := minXExp_le (Finsupp.mem_support_iff.mpr hcoeff_ne)
    dsimp only at hle
    linarith
  · obtain ⟨r, hr, hreq⟩ := exists_mem_support_minXExp hUV
    obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul hr
    rw [← hreq]
    exact add_le_add (minXExp_le hp) (minXExp_le hq)

private theorem isPolynomialSupport_quotient_of_joseph {ρ σ dA dB : ℤ}
    (hgcd : Int.gcd ρ σ = 1) (hsum : 0 < ρ + σ) (hdB : 0 < dB)
    {A B F : LaurentPolyY K} (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hF0 : F ≠ 0)
    (hA : IsWeightedHomog ρ σ dA A) (hB : IsWeightedHomog ρ σ dB B)
    (hC0 : laurentBracket A B ≠ 0)
    (hCB : laurentBracket (laurentBracket A B) B = 0)
    (hdiv : laurentBracket A B * F = A * B)
    (hApoly : IsPolynomialSupport A) (hBpoly : IsPolynomialSupport B) :
    IsPolynomialSupport F := by
  let D := laurentBracket A B
  have hD_hom : IsWeightedHomog ρ σ (dA + dB - (ρ + σ)) D :=
    isWeightedHomog_laurentBracket hA hB
  obtain ⟨pA, hpA, hpAx⟩ := exists_mem_support_minXExp hA0
  obtain ⟨pB, hpB, hpBx⟩ := exists_mem_support_minXExp hB0
  obtain ⟨pD, hpD, hpDx⟩ := exists_mem_support_minXExp hC0
  have hα_nn : 0 ≤ minXExp A := hpAx ▸ hApoly pA hpA
  have hβ_nn : 0 ≤ minXExp B := hpBx ▸ hBpoly pB hpB
  have hD_le : minXExp D ≤ minXExp A + minXExp B := by
    by_cases hσ0 : σ = 0
    · subst hσ0
      have hρ1 : ρ = 1 := by
        have habs : ρ.natAbs = 1 := by simpa using hgcd
        rcases Int.natAbs_eq_iff.mp habs with rfl | rfl <;> omega
      subst hρ1
      have hwA := hA pA hpA; have hwB := hB pB hpB; have hwD := hD_hom pD hpD
      unfold weight at hwA hwB hwD
      linarith
    · have uniq_minX : ∀ {H : LaurentPolyY K} {d : ℤ}, IsWeightedHomog ρ σ d H →
          ∀ {p₀ p : ℤ × ℕ}, p₀ ∈ H.coeff.support → p ∈ H.coeff.support →
          p₀.1 = p.1 → p = p₀ := by
        intro H d hH p₀ p hp₀ hp h1
        have hw₀ := hH p₀ hp₀; have hwp := hH p hp
        unfold weight at hw₀ hwp
        rw [h1] at hw₀
        have h2 : (p.2 : ℤ) = (p₀.2 : ℤ) := mul_left_cancel₀ hσ0 (by linarith)
        exact Prod.ext h1.symm (Int.ofNat.inj h2)
      -- From `[D, B] = 0`, bracket at `(minXExp D + minXExp B - 1, pD.2 + pB.2 - 1)` vanishes:
      have hdet_DB : pD.1 * (pB.2 : ℤ) = (pD.2 : ℤ) * pB.1 := by
        by_contra hne
        have hjnot0 : ¬ (pD.2 = 0 ∧ pB.2 = 0) := by
          rintro ⟨h1, h2⟩; apply hne; simp [h1, h2]
        have hc0 : (laurentBracket D B).coeff (pD.1 + pB.1 - 1, pD.2 + pB.2 - 1) = 0 := by
          rw [hCB]; rfl
        have hbr_sum : laurentBracket D B = ∑ p ∈ D.coeff.support, ∑ q ∈ B.coeff.support,
            laurentBracket (monom p.1 p.2 (D.coeff p)) (monom q.1 q.2 (B.coeff q)) := by
          conv_lhs => rw [eq_sum_support D, eq_sum_support B]
          rw [laurentBracket_sum_left]
          refine Finset.sum_congr rfl fun p _ => laurentBracket_sum_right _ _ _
        rw [hbr_sum, coeff_sum, Finset.sum_eq_single pD] at hc0
        · rw [coeff_sum, Finset.sum_eq_single pB] at hc0
          · simp only [laurentBracket_monom, hjnot0, ↓reduceIte, coeff_monom_same] at hc0
            have hdK : ((pD.1 * (pB.2 : ℤ) - (pD.2 : ℤ) * pB.1 : ℤ) : K) ≠ 0 := by
              exact_mod_cast sub_ne_zero.mpr hne
            exact mul_ne_zero hdK
              (mul_ne_zero (Finsupp.mem_support_iff.mp hpD) (Finsupp.mem_support_iff.mp hpB)) hc0
          · intro q hq hqpB
            rw [laurentBracket_monom]
            split_ifs with hj0
            · simp
            · have hne_pt : (pD.1 + q.1 - 1, pD.2 + q.2 - 1) ≠
                  (pD.1 + pB.1 - 1, pD.2 + pB.2 - 1) := by
                intro heq
                exact hqpB (uniq_minX hB hpB hq (by have := (Prod.mk.inj heq).1; omega))
              simp [coeff_monom, hne_pt]
          · intro hn; exact absurd hpB hn
        · intro p hp hppD
          rw [coeff_sum]
          refine Finset.sum_eq_zero fun q hq => ?_
          rw [laurentBracket_monom]
          split_ifs with hj0
          · simp
          · have hne_pt : (p.1 + q.1 - 1, p.2 + q.2 - 1) ≠
                (pD.1 + pB.1 - 1, pD.2 + pB.2 - 1) := by
              intro heq
              have h1 := (Prod.mk.inj heq).1
              have hpx : minXExp D ≤ p.1 := minXExp_le hp
              have hqx : minXExp B ≤ q.1 := minXExp_le hq
              exact hppD (uniq_minX hD_hom hpD hp (by linarith))
            simp [coeff_monom, hne_pt]
        · intro hn; exact absurd hpD hn
      have hwA := hA pA hpA; have hwB := hB pB hpB; have hwD := hD_hom pD hpD
      unfold weight at hwA hwB hwD
      have hrel_DB : dB * pD.1 = (dA + dB - (ρ + σ)) * pB.1 := by
        have : σ * (dB * pD.1 - (dA + dB - (ρ + σ)) * pB.1) = 0 := by
          linear_combination -pD.1 * σ * hwB + pB.1 * σ * hwD + σ ^ 2 * hdet_DB
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hσ0)
      by_cases hdet_AB : pA.1 * (pB.2 : ℤ) = (pA.2 : ℤ) * pB.1
      · have hrel_AB : dB * pA.1 = dA * pB.1 := by
          have : σ * (dB * pA.1 - dA * pB.1) = 0 := by
            linear_combination -pA.1 * σ * hwB + pB.1 * σ * hwA + σ ^ 2 * hdet_AB
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hσ0)
        have hdB_ineq : dB * pD.1 ≤ dB * (pA.1 + pB.1) := by
          have h1 : (dA + dB - (ρ + σ)) * pB.1 =
              dA * pB.1 + dB * pB.1 - (ρ + σ) * pB.1 := by ring
          rw [hrel_DB, h1, ← hrel_AB]
          have hnonneg : 0 ≤ (ρ + σ) * pB.1 := mul_nonneg (le_of_lt hsum) (by linarith)
          linarith
        have : pD.1 ≤ pA.1 + pB.1 := by nlinarith
        linarith
      · have hjnot0 : ¬ (pA.2 = 0 ∧ pB.2 = 0) := by
          rintro ⟨h1, h2⟩; apply hdet_AB; simp [h1, h2]
        have hD_coeff_ne : D.coeff (pA.1 + pB.1 - 1, pA.2 + pB.2 - 1) ≠ 0 := by
          have hbr_sum : D = ∑ p ∈ A.coeff.support, ∑ q ∈ B.coeff.support,
              laurentBracket (monom p.1 p.2 (A.coeff p)) (monom q.1 q.2 (B.coeff q)) := by
            dsimp [D]
            conv_lhs => rw [eq_sum_support A, eq_sum_support B]
            rw [laurentBracket_sum_left]
            refine Finset.sum_congr rfl fun p _ => laurentBracket_sum_right _ _ _
          rw [hbr_sum, coeff_sum, Finset.sum_eq_single pA]
          · rw [coeff_sum, Finset.sum_eq_single pB]
            · simp only [laurentBracket_monom, hjnot0, ↓reduceIte, coeff_monom_same]
              have hdK : ((pA.1 * (pB.2 : ℤ) - (pA.2 : ℤ) * pB.1 : ℤ) : K) ≠ 0 := by
                exact_mod_cast sub_ne_zero.mpr hdet_AB
              exact mul_ne_zero hdK
                (mul_ne_zero (Finsupp.mem_support_iff.mp hpA) (Finsupp.mem_support_iff.mp hpB))
            · intro q hq hqpB
              rw [laurentBracket_monom]
              split_ifs with hj0
              · simp
              · have hne_pt : (pA.1 + q.1 - 1, pA.2 + q.2 - 1) ≠
                    (pA.1 + pB.1 - 1, pA.2 + pB.2 - 1) := by
                  intro heq
                  exact hqpB (uniq_minX hB hpB hq (by have := (Prod.mk.inj heq).1; omega))
                simp [coeff_monom, hne_pt]
            · intro hn; exact absurd hpB hn
          · intro p hp hppA
            rw [coeff_sum]
            refine Finset.sum_eq_zero fun q hq => ?_
            rw [laurentBracket_monom]
            split_ifs with hj0
            · simp
            · have hne_pt : (p.1 + q.1 - 1, p.2 + q.2 - 1) ≠
                  (pA.1 + pB.1 - 1, pA.2 + pB.2 - 1) := by
                intro heq
                have h1 := (Prod.mk.inj heq).1
                have hpx : minXExp A ≤ p.1 := minXExp_le hp
                have hqx : minXExp B ≤ q.1 := minXExp_le hq
                exact hppA (uniq_minX hA hpA hp (by linarith))
              simp [coeff_monom, hne_pt]
          · intro hn; exact absurd hpA hn
        have hle := minXExp_le (Finsupp.mem_support_iff.mpr hD_coeff_ne)
        dsimp only at hle
        linarith
  have hminF : 0 ≤ minXExp F := by
    have hmul := minXExp_mul hC0 hF0
    rw [hdiv, minXExp_mul hA0 hB0] at hmul
    linarith
  intro p hp
  exact le_trans hminF (minXExp_le hp)

/-- **Unconditional Homogeneous Joseph (1975) Lemma 2.2** in `LaurentPolyY K` (with polynomial
preservation in `K[x, y]`): let `(ρ, σ) ∈ ℤ²` satisfy `gcd(ρ, σ) = 1` and `ρ + σ > 0`, and let
`A, B ∈ L^{(1)} \ {0}` be `(ρ, σ)`-homogeneous of weights `dA, dB` with **`dB > 0`**,
`[A, B] ≠ 0`, and `[[A, B], B] = 0`. Then there exists a unique nonzero `(ρ, σ)`-homogeneous
`F ∈ L^{(1)}` of weight `ρ + σ` such that `[A, B] * F = A * B`, `[F, B] = B`, and whenever
`A, B ∈ K[x, y]` (`IsPolynomialSupport`), `F ∈ K[x, y]` (`IsPolynomialSupport F`). -/
theorem laurent_homogeneous_joseph_lemma {ρ σ dA dB : ℤ}
    (hgcd : Int.gcd ρ σ = 1) (hsum : 0 < ρ + σ) (hdB : 0 < dB)
    {A B : LaurentPolyY K} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hA : IsWeightedHomog ρ σ dA A) (hB : IsWeightedHomog ρ σ dB B)
    (hC0 : laurentBracket A B ≠ 0)
    (hCB : laurentBracket (laurentBracket A B) B = 0) :
    ∃ F : LaurentPolyY K,
      F ≠ 0 ∧
      IsWeightedHomog ρ σ (ρ + σ) F ∧
      laurentBracket A B * F = A * B ∧
      laurentBracket F B = B ∧
      (IsPolynomialSupport A → IsPolynomialSupport B → IsPolynomialSupport F) := by
  obtain ⟨D, hD_def⟩ : ∃ D : LaurentPolyY K, D = laurentBracket A B := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := hD_def ▸ hC0
  have hDB0_br : laurentBracket D B = 0 := hD_def ▸ hCB
  have hD_hom : IsWeightedHomog ρ σ (dA + dB - (ρ + σ)) D :=
    hD_def ▸ isWeightedHomog_laurentBracket hA hB
  -- Establish existence of `(ρ, σ)`-homogeneous `F` of weight `ρ + σ` with `D * F = A * B`.
  have hexists_F : ∃ F : LaurentPolyY K,
      F ≠ 0 ∧ IsWeightedHomog ρ σ (ρ + σ) F ∧ D * F = A * B := by
    by_cases hρ : ρ ≠ 0
    · obtain ⟨a, ha_def⟩ : ∃ a : Polynomial K, a = dehomX A := ⟨_, rfl⟩
      obtain ⟨b, hb_def⟩ : ∃ b : Polynomial K, b = dehomX B := ⟨_, rfl⟩
      obtain ⟨c, hc_def⟩ : ∃ c : Polynomial K, c = dehomX D := ⟨_, rfl⟩
      have ha : a ≠ 0 := fun h0 => hA0
        (dehomX_injective_of_isWeightedHomog hρ hA (isWeightedHomog_zero ρ σ dA)
          (by rw [← ha_def, h0, map_zero]))
      have hb : b ≠ 0 := fun h0 => hB0
        (dehomX_injective_of_isWeightedHomog hρ hB (isWeightedHomog_zero ρ σ dB)
          (by rw [← hb_def, h0, map_zero]))
      have hc : c ≠ 0 := fun h0 => hD0
        (dehomX_injective_of_isWeightedHomog hρ hD_hom
          (isWeightedHomog_zero ρ σ (dA + dB - (ρ + σ))) (by rw [← hc_def, h0, map_zero]))
      have hcomm_dehom : Polynomial.C ((dA + dB - (ρ + σ) : ℤ) : K) * c * b.derivative =
          Polynomial.C (dB : K) * c.derivative * b := by
        have h := dehomX_laurentBracket_of_isWeightedHomog hD_hom hB
        rw [hDB0_br, map_zero, mul_zero, ← hc_def, ← hb_def] at h
        exact sub_eq_zero.mp h.symm
      have heuler_dehom : (1 : Polynomial K) *
          (Polynomial.C (dA : K) * a * b.derivative -
            Polynomial.C (dB : K) * a.derivative * b) +
          Polynomial.C ((0 : ℤ) : K) * (a * b) = Polynomial.C (ρ : K) * c := by
        have h := dehomX_laurentBracket_of_isWeightedHomog hA hB
        rw [← hD_def, ← ha_def, ← hb_def, ← hc_def] at h
        simp only [one_mul, Int.cast_zero, map_zero, zero_mul, add_zero]
        exact h.symm
      have hdvd : c ∣ a * b := dvd_mul_of_euler_wronskian ha hb hc hdB hsum
        (fun π hπ h1 => (irreducible_of_normalized_factor π hπ).not_isUnit (isUnit_of_dvd_one h1))
        hcomm_dehom heuler_dehom
      rcases hdvd with ⟨q, hq_eq⟩
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq_eq ▸ mul_ne_zero ha hb)
      -- Lift `q ∈ K[Y]` to `(ρ, σ)`-homogeneous `F ∈ L^{(1)}` of weight `ρ + σ`.
      have hsupp_div : ∀ {H : LaurentPolyY K} {d : ℤ}, IsWeightedHomog ρ σ d H →
          ∀ k ∈ (dehomX H).support, ρ ∣ (d - σ * (k : ℤ)) := by
        intro H d hH k hk
        have hkne : (dehomX H).coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
        by_contra hndvd
        apply hkne
        refine coeff_dehomX_eq_zero_of_no_point hH k fun i hwi => ?_
        exfalso; apply hndvd
        refine ⟨i, ?_⟩
        unfold weight at hwi; linarith
      have hAB_hom : IsWeightedHomog ρ σ (dA + dB) (A * B) := isWeightedHomog_mul hA hB
      have hq_div : ∀ j ∈ q.support, ρ ∣ ((ρ + σ) - σ * (j : ℤ)) := by
        by_contra hbad
        push Not at hbad
        let badSet : Finset ℕ := q.support.filter (fun j => ¬ (ρ ∣ ((ρ + σ) - σ * (j : ℤ))))
        have hbad_ne : badSet.Nonempty := by
          rcases hbad with ⟨j, hj, hnd⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨hj, hnd⟩⟩
        let j₀ : ℕ := badSet.min' hbad_ne
        have hj₀_mem : j₀ ∈ badSet := Finset.min'_mem badSet hbad_ne
        have hj₀_supp : j₀ ∈ q.support := (Finset.mem_filter.mp hj₀_mem).1
        have hj₀_ndvd : ¬ (ρ ∣ ((ρ + σ) - σ * (j₀ : ℤ))) := (Finset.mem_filter.mp hj₀_mem).2
        have hc_supp_ne : c.support.Nonempty := Polynomial.support_nonempty.mpr hc
        let j₂ : ℕ := c.support.min' hc_supp_ne
        have hj₂_supp : j₂ ∈ c.support := Finset.min'_mem c.support hc_supp_ne
        have hj₂_dvd : ρ ∣ ((dA + dB - (ρ + σ)) - σ * (j₂ : ℤ)) :=
          hsupp_div hD_hom j₂ (hc_def ▸ hj₂_supp)
        have hsum_not_supp : j₂ + j₀ ∉ (dehomX (A * B)).support := by
          intro hmem
          have hd1 := hsupp_div hAB_hom (j₂ + j₀) hmem
          have hd2 : ρ ∣ ((dA + dB) - σ * ((j₂ + j₀ : ℕ) : ℤ) -
              ((dA + dB - (ρ + σ)) - σ * (j₂ : ℤ))) := dvd_sub hd1 hj₂_dvd
          have heq : (dA + dB) - σ * ((j₂ + j₀ : ℕ) : ℤ) -
              ((dA + dB - (ρ + σ)) - σ * (j₂ : ℤ)) = (ρ + σ) - σ * (j₀ : ℤ) := by
            push_cast; ring
          rw [heq] at hd2
          exact hj₀_ndvd hd2
        have hlhs0 : (c * q).coeff (j₂ + j₀) = 0 := by
          have hab_dehom : a * b = dehomX (A * B) := by
            rw [ha_def, hb_def, map_mul]
          rw [← hq_eq, hab_dehom]
          exact Polynomial.notMem_support_iff.mp hsum_not_supp
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (j₂, j₀)] at hlhs0
        · exact mul_ne_zero (Polynomial.mem_support_iff.mp hj₂_supp)
            (Polynomial.mem_support_iff.mp hj₀_supp) hlhs0
        · intro x hx hne
          have hanti : x.1 + x.2 = j₂ + j₀ := Finset.mem_antidiagonal.mp hx
          by_cases hx1 : x.1 ∈ c.support
          · by_cases hx2 : x.2 ∈ q.support
            · have hge2 : j₂ ≤ x.1 := Finset.min'_le c.support x.1 hx1
              have hlt0 : x.2 < j₀ := by
                have : x.2 ≠ j₀ := fun h => hne (Prod.ext (by omega) h)
                omega
              have hx2_not_bad : x.2 ∉ badSet := fun hm =>
                not_le_of_gt hlt0 (Finset.min'_le badSet x.2 hm)
              have hx2_dvd : ρ ∣ ((ρ + σ) - σ * (x.2 : ℤ)) := by
                by_contra hnd
                exact hx2_not_bad (Finset.mem_filter.mpr ⟨hx2, hnd⟩)
              have hx1_dvd : ρ ∣ ((dA + dB - (ρ + σ)) - σ * (x.1 : ℤ)) :=
                hsupp_div hD_hom x.1 (hc_def ▸ hx1)
              have htot_dvd : ρ ∣ (((dA + dB - (ρ + σ)) - σ * (x.1 : ℤ)) +
                  ((ρ + σ) - σ * (x.2 : ℤ)) -
                  ((dA + dB - (ρ + σ)) - σ * (j₂ : ℤ))) :=
                dvd_sub (dvd_add hx1_dvd hx2_dvd) hj₂_dvd
              have heq : ((dA + dB - (ρ + σ)) - σ * (x.1 : ℤ)) +
                  ((ρ + σ) - σ * (x.2 : ℤ)) -
                  ((dA + dB - (ρ + σ)) - σ * (j₂ : ℤ)) =
                  (ρ + σ) - σ * (j₀ : ℤ) := by
                have hantiZ : (x.1 : ℤ) + (x.2 : ℤ) = (j₂ : ℤ) + (j₀ : ℤ) := by
                  exact_mod_cast hanti
                linear_combination -σ * hantiZ
              rw [heq] at htot_dvd
              exact absurd htot_dvd hj₀_ndvd
            · rw [Polynomial.notMem_support_iff.mp hx2, mul_zero]
          · rw [Polynomial.notMem_support_iff.mp hx1, zero_mul]
        · intro hn
          exact absurd (Finset.mem_antidiagonal.mpr (rfl : j₂ + j₀ = j₂ + j₀)) hn
      obtain ⟨F, hF_def⟩ : ∃ F : LaurentPolyY K,
          F = ∑ j ∈ q.support, monom (((ρ + σ) - σ * (j : ℤ)) / ρ) j (q.coeff j) := ⟨_, rfl⟩
      have hF_hom : IsWeightedHomog ρ σ (ρ + σ) F := by
        intro p hp
        have hpc := Finsupp.mem_support_iff.mp hp
        rw [hF_def] at hpc
        rw [coeff_sum] at hpc
        obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpc
        rw [coeff_monom] at hjne
        have heq : ((((ρ + σ) - σ * (j : ℤ)) / ρ), j) = p := by
          by_contra hne; simp [hne] at hjne
        rw [← heq]
        unfold weight
        dsimp only
        have hmul := Int.mul_ediv_cancel' (hq_div j hj)
        linarith
      have hdehom_F : dehomX F = q := by
        rw [hF_def, map_sum]
        conv_rhs => rw [q.as_sum_support]
        refine Finset.sum_congr rfl fun j _ => dehomX_monom _ _ _
      have hF_ne : F ≠ 0 := fun h0 => hq_ne (by rw [← hdehom_F, h0, map_zero])
      have hDF_hom : IsWeightedHomog ρ σ (dA + dB) (D * F) := by
        have h := isWeightedHomog_mul hD_hom hF_hom
        rwa [show (dA + dB - (ρ + σ)) + (ρ + σ) = dA + dB by ring] at h
      have hDF : D * F = A * B := by
        apply dehomX_injective_of_isWeightedHomog hρ hDF_hom hAB_hom
        rw [map_mul, map_mul, ← hc_def, hdehom_F, ← ha_def, ← hb_def, ← hq_eq]
      exact ⟨F, hF_ne, hF_hom, hDF⟩
    · push Not at hρ
      subst hρ
      have hσ1 : σ = 1 := by
        have habs : σ.natAbs = 1 := by simpa using hgcd
        rcases Int.natAbs_eq_iff.mp habs with rfl | rfl <;> omega
      subst hσ1
      obtain ⟨jA, NA, fA, hjA, _, hfA_ne, hfA0, hAeq⟩ :=
        decompose_rho_zero (Or.inl rfl) hA0 hA
      obtain ⟨jB, NB, fB, hjB, _, hfB_ne, hfB0, hBeq⟩ :=
        decompose_rho_zero (Or.inl rfl) hB0 hB
      obtain ⟨jD, ND, fD, hjD, _, hfD_ne, hfD0, hDeq⟩ :=
        decompose_rho_zero (Or.inl rfl) hD0 hD_hom
      have hjA_eq : (jA : ℤ) = dA := by linarith
      have hjB_eq : (jB : ℤ) = dB := by linarith
      have hjD_eq : (jD : ℤ) = dA + dB - 1 := by linarith
      have hjB_pos : 1 ≤ jB := by omega
      have hDB0 : laurentBracket (ofXShiftPoly ND jD fD) (ofXShiftPoly NB jB fB) = 0 := by
        rwa [← hDeq, ← hBeq]
      rw [laurentBracket_ofXShiftPoly ND NB jD jB fD fB (by omega)] at hDB0
      have hDB_poly0 : Polynomial.X *
          (Polynomial.C ((jB : ℤ) : K) * fD.derivative * fB -
            Polynomial.C ((jD : ℤ) : K) * fD * fB.derivative) +
          Polynomial.C (((jD : ℤ) * NB - (jB : ℤ) * ND : ℤ) : K) * (fD * fB) = 0 := by
        ext k
        have hc := congrArg (fun R : LaurentPolyY K =>
          R.coeff ((k : ℤ) - (ND + NB + 1), jD + jB - 1)) hDB0
        rw [coeff_ofXShiftPoly, coeff_zero] at hc
        have hcond : jD + jB - 1 = jD + jB - 1 ∧
            0 ≤ ((k : ℤ) - (ND + NB + 1)) + (ND + NB + 1) := ⟨rfl, by omega⟩
        simp only [hcond, and_self, ↓reduceIte] at hc
        have hk : (((k : ℤ) - (ND + NB + 1) + (ND + NB + 1)).toNat) = k := by omega
        rw [hk] at hc; simpa using hc
      have hc0 : (((jD : ℤ) * NB - (jB : ℤ) * ND : ℤ) : K) * (fD.coeff 0 * fB.coeff 0) = 0 := by
        have h := congrArg (fun q : Polynomial K => q.coeff 0) hDB_poly0
        simpa [Polynomial.mul_coeff_zero] using h
      have hND_NB : (jD : ℤ) * NB = (jB : ℤ) * ND := by
        have hK : (((jD : ℤ) * NB - (jB : ℤ) * ND : ℤ) : K) = 0 :=
          (mul_eq_zero.mp hc0).resolve_right (mul_ne_zero hfD0 hfB0)
        have hZ : (jD : ℤ) * NB - (jB : ℤ) * ND = 0 := by exact_mod_cast hK
        linarith
      rw [show (jD : ℤ) * NB - (jB : ℤ) * ND = 0 by linarith, Int.cast_zero, map_zero, zero_mul,
        add_zero] at hDB_poly0
      have hcomm_f : Polynomial.C ((dA + dB - 1 : ℤ) : K) * fD * fB.derivative =
          Polynomial.C (dB : K) * fD.derivative * fB := by
        have hsub0 := (mul_eq_zero.mp hDB_poly0).resolve_left Polynomial.X_ne_zero
        rw [hjD_eq, hjB_eq] at hsub0
        exact (sub_eq_zero.mp hsub0).symm
      --Relate `[A, B] = D` in `Polynomial K` by shifting to `M = max (NA + NB + 1) ND`.
      let M : ℤ := max (NA + NB + 1) ND
      let e₁ : ℕ := (M - (NA + NB + 1)).toNat
      let e₂ : ℕ := (M - ND).toNat
      have he₁Z : (e₁ : ℤ) = M - (NA + NB + 1) := Int.toNat_of_nonneg (by dsimp [M]; omega)
      have he₂Z : (e₂ : ℤ) = M - ND := Int.toNat_of_nonneg (by dsimp [M]; omega)
      have hAB_eq_D : laurentBracket (ofXShiftPoly NA jA fA) (ofXShiftPoly NB jB fB) =
          ofXShiftPoly ND jD fD := by
        rw [← hAeq, ← hBeq, ← hDeq, hD_def]
      rw [laurentBracket_ofXShiftPoly NA NB jA jB fA fB (by omega)] at hAB_eq_D
      let gAB : Polynomial K :=
        Polynomial.X *
          (Polynomial.C ((jB : ℤ) : K) * fA.derivative * fB -
            Polynomial.C ((jA : ℤ) : K) * fA * fB.derivative) +
          Polynomial.C (((jA : ℤ) * NB - (jB : ℤ) * NA : ℤ) : K) * (fA * fB)
      have hshift_poly : Polynomial.X ^ e₁ * gAB = Polynomial.X ^ e₂ * fD := by
        ext k
        have hc := congrArg (fun R : LaurentPolyY K => R.coeff ((k : ℤ) - M, jD)) hAB_eq_D
        have hjAB : jA + jB - 1 = jD := by omega
        change (ofXShiftPoly (NA + NB + 1) (jA + jB - 1) gAB).coeff ((k : ℤ) - M, jD) =
          (ofXShiftPoly ND jD fD).coeff ((k : ℤ) - M, jD) at hc
        rw [hjAB, coeff_ofXShiftPoly, coeff_ofXShiftPoly] at hc
        rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
        by_cases hk1 : e₁ ≤ k
        · have h1 : 0 ≤ ((k : ℤ) - M) + (NA + NB + 1) := by omega
          have hidx1 : (((k : ℤ) - M + (NA + NB + 1)).toNat) = k - e₁ := by omega
          simp only [true_and, h1, hk1, ↓reduceIte, hidx1] at hc ⊢
          by_cases hk2 : e₂ ≤ k
          · have h2 : 0 ≤ ((k : ℤ) - M) + ND := by omega
            have hidx2 : (((k : ℤ) - M + ND).toNat) = k - e₂ := by omega
            simp only [h2, hk2, ↓reduceIte, hidx2] at hc ⊢
            exact hc
          · have h2 : ¬ (0 ≤ ((k : ℤ) - M) + ND) := by omega
            simp only [h2, hk2, ↓reduceIte] at hc ⊢
            exact hc
        · have h1 : ¬ (0 ≤ ((k : ℤ) - M) + (NA + NB + 1)) := by omega
          simp only [true_and, h1, hk1, ↓reduceIte] at hc ⊢
          by_cases hk2 : e₂ ≤ k
          · have h2 : 0 ≤ ((k : ℤ) - M) + ND := by omega
            have hidx2 : (((k : ℤ) - M + ND).toNat) = k - e₂ := by omega
            simp only [h2, hk2, ↓reduceIte, hidx2] at hc ⊢
            exact hc
          · simp only [hk2, ↓reduceIte]
      have heuler_f : (-Polynomial.X ^ (e₁ + 1)) *
          (Polynomial.C (dA : K) * fA * fB.derivative -
            Polynomial.C (dB : K) * fA.derivative * fB) +
          Polynomial.X ^ e₁ *
            (Polynomial.C (((jA : ℤ) * NB - (jB : ℤ) * NA : ℤ) : K) * (fA * fB)) =
          Polynomial.X ^ e₂ * fD := by
        rw [← hshift_poly]
        dsimp [gAB]
        rw [hjA_eq, hjB_eq, pow_succ]
        ring
      -- Wait: `heuler_f` has `X ^ e₁ * C μ * (fA * fB)`; factor `X ^ e₁`? Notice `e₁ = 0 ∨ e₂ = 0`!
      -- Even better: for EVERY `π ∈ normalizedFactors fD`, `¬ (π ∣ X ^ (e₁ + 1))` because `fD.coeff 0 ≠ 0`!
      -- Wait: `dvd_mul_of_euler_wronskian` expects `C μ * (fA * fB)` without `X ^ e₁`!
      -- Look! Either `M = NA + NB + 1` (so `e₁ = 0` and `X ^ e₁ = 1`!) OR `M = ND > NA + NB + 1`, in which case `e₂ = 0`, so `fD = X ^ e₁ * gAB` with `e₁ ≥ 1`, IMPOSSIBLE because `fD.coeff 0 ≠ 0`!!
      have he₁_zero : e₁ = 0 := by
        by_contra he₁_ne
        have he₂0 : e₂ = 0 := by dsimp [e₁, e₂, M] at he₁_ne ⊢; omega
        rw [he₂0, pow_zero, one_mul] at hshift_poly
        have hc_zero := congrArg (fun q : Polynomial K => q.coeff 0) hshift_poly
        rw [Polynomial.coeff_X_pow_mul'] at hc_zero
        simp only [show ¬ (e₁ ≤ 0) by omega, ↓reduceIte] at hc_zero
        exact hfD0 hc_zero.symm
      rw [he₁_zero, zero_add, pow_one, pow_zero, one_mul] at heuler_f
      have hdvd_f : fD ∣ fA * fB := by
        refine dvd_mul_of_euler_wronskian hfA_ne hfB_ne hfD_ne hdB (by norm_num : (0 : ℤ) < 1)
          ?_ hcomm_f heuler_f
        intro π hπ hdvd_negX
        have hdvdX : π ∣ Polynomial.X := by
          rcases hdvd_negX with ⟨u, hu⟩
          exact ⟨-u, by linear_combination -hu⟩
        have hπ_irred := irreducible_of_normalized_factor π hπ
        have hdeg_π : 1 ≤ π.natDegree := natDegree_pos_of_irreducible hπ_irred
        have hdeg_le : π.natDegree ≤ (Polynomial.X : Polynomial K).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvdX Polynomial.X_ne_zero
        rw [Polynomial.natDegree_X] at hdeg_le
        have hdeg1 : π.natDegree = 1 := by omega
        rcases hdvdX with ⟨u, hu⟩
        have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ Polynomial.X_ne_zero)
        have hudeg : u.natDegree = 0 := by
          have hm := Polynomial.natDegree_mul hπ_irred.ne_zero hu_ne
          rw [ ← hu, Polynomial.natDegree_X, hdeg1] at hm; omega
        have huC := Polynomial.eq_C_of_natDegree_eq_zero hudeg
        have huc0 : u.coeff 0 ≠ 0 := fun h0 => hu_ne (by rw [huC, h0, map_zero])
        have hX_dvd_fD : Polynomial.X ∣ fD := by
          have hπ_dvd : π ∣ fD := dvd_of_mem_normalizedFactors hπ
          rcases hπ_dvd with ⟨v, hv⟩
          let c₀ : K := u.coeff 0
          have huC' : u = Polynomial.C c₀ := huC
          refine ⟨Polynomial.C c₀⁻¹ * v, ?_⟩
          rw [hu, huC']
          calc fD = π * (Polynomial.C c₀ * Polynomial.C c₀⁻¹) * v := by
                rw [← map_mul, mul_inv_cancel₀ huc0, map_one, mul_one, ← hv]
            _ = π * Polynomial.C c₀ * (Polynomial.C c₀⁻¹ * v) := by ring
        rcases hX_dvd_fD with ⟨w, hw⟩
        have := congrArg (fun q : Polynomial K => q.coeff 0) hw
        simp at this
        exact hfD0 this
      rcases hdvd_f with ⟨q, hq_eq⟩
      let F : LaurentPolyY K := ofXShiftPoly (NA + NB - ND) 1 q
      have hDF : D * F = A * B := by
        rw [hDeq, hAeq, hBeq]
        dsimp [F]
        rw [ofXShiftPoly_mul, ofXShiftPoly_mul]
        have hN : ND + (NA + NB - ND) = NA + NB := by ring
        have hj : jD + 1 = jA + jB := by omega
        rw [hN, hj, ← hq_eq]
      have hF_hom : IsWeightedHomog 0 1 (0 + 1) F := by
        intro p hp
        have hc := Finsupp.mem_support_iff.mp hp
        dsimp [F] at hc
        rw [coeff_ofXShiftPoly] at hc
        have hj1 : p.2 = 1 := by
          by_contra hne; simp [hne] at hc
        unfold weight; rw [hj1]; norm_num
      have hF_ne : F ≠ 0 := right_ne_zero_of_mul (hDF ▸ mul_ne_zero hA0 hB0)
      exact ⟨F, hF_ne, hF_hom, hDF⟩
  obtain ⟨F, hF_ne, hF_hom, hDF⟩ := hexists_F
  have hDF' : laurentBracket A B * F = A * B := hD_def ▸ hDF
  -- Deduce `[F, B] = B` from `D * F = A * B`, `D = [A, B] ≠ 0`, and `[D, B] = 0`.
  have hFB : laurentBracket F B = B := by
    have h1 : laurentBracket (D * F) B = D * laurentBracket F B := by
      rw [laurentBracket_mul_left, hDB0_br, mul_zero, add_zero]
    have h2 : laurentBracket (A * B) B = D * B := by
      rw [laurentBracket_mul_left, laurentBracket_self, mul_zero, zero_add, hD_def, mul_comm]
    rw [hDF] at h1
    exact mul_left_cancel₀ hD0 (h1.symm.trans h2)
  exact ⟨F, hF_ne, hF_hom, hDF', hFB, fun hAp hBp =>
    isPolynomialSupport_quotient_of_joseph hgcd hsum hdB hA0 hB0 hF_ne hA hB hC0 hCB hDF' hAp hBp⟩

/-- **Sharpness of `v_{ρ,σ}(B) > 0` in Homogeneous Joseph Lemma 2.2**: at `(ρ, σ) = (1, 1)`
(`gcd(1, 1) = 1`, `ρ + σ = 2 > 0`), there exist nonzero `(1, 1)`-homogeneous Laurent polynomials
`A, B ∈ L^{(1)}` of negative weight `v_{1,1}(A) = v_{1,1}(B) = -1 < 0` satisfying `[A, B] ≠ 0`
and `[[A, B], B] = 0`, yet `[A, B]` does **not** divide `A * B` in `L^{(1)}`. -/
theorem joseph_lemma_fails_for_negative_weight :
    ∃ A B : LaurentPolyY K,
      A ≠ 0 ∧ B ≠ 0 ∧
      IsWeightedHomog 1 1 (-1) A ∧
      IsWeightedHomog 1 1 (-1) B ∧
      laurentBracket A B ≠ 0 ∧
      laurentBracket (laurentBracket A B) B = 0 ∧
      ¬ (laurentBracket A B ∣ A * B) := by
  let B : LaurentPolyY K := monom (-1) 0 1 + monom (-2) 1 1
  let A : LaurentPolyY K := monom 3 0 1 * B ^ 4 - B
  have hB_hom : IsWeightedHomog 1 1 (-1) B := by
    refine isWeightedHomog_add ?_ ?_
    · simpa [weight] using isWeightedHomog_monom (K := K) 1 1 (-1) 0 1
    · simpa [weight] using isWeightedHomog_monom (K := K) 1 1 (-2) 1 1
  have hB4_hom : IsWeightedHomog 1 1 (-4) (B ^ 4) := by
    have h2 : IsWeightedHomog 1 1 (-2) (B * B) := by
      simpa using isWeightedHomog_mul hB_hom hB_hom
    have h4 : IsWeightedHomog 1 1 (-4) ((B * B) * (B * B)) := by
      simpa using isWeightedHomog_mul h2 h2
    simpa [pow_succ, pow_zero, mul_assoc] using h4
  have hA_hom : IsWeightedHomog 1 1 (-1) A := by
    refine isWeightedHomog_sub ?_ hB_hom
    have hm3 : IsWeightedHomog 1 1 3 (monom 3 0 (1 : K)) := by
      simpa [weight] using isWeightedHomog_monom (K := K) 1 1 3 0 1
    simpa using isWeightedHomog_mul hm3 hB4_hom
  have hdehom_B : dehomX B = 1 + Polynomial.X := by
    dsimp [B]
    rw [map_add, dehomX_monom, dehomX_monom, Polynomial.monomial_one_one_eq_X]
    rfl
  have hdehom_A : dehomX A = (1 + Polynomial.X) ^ 4 - (1 + Polynomial.X) := by
    dsimp [A]
    rw [map_sub, map_mul, map_pow, dehomX_monom, hdehom_B]
    change 1 * (1 + Polynomial.X) ^ 4 - (1 + Polynomial.X) = _
    rw [one_mul]
  have hB_ne : B ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial K => p.eval 0) (h0 ▸ hdehom_B)
    simp at this
  have hA_ne : A ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial K => p.eval 1) (h0 ▸ hdehom_A)
    norm_num at this
  have hbr_X3_B : laurentBracket (monom 3 0 (1 : K)) B = C 3 := by
    dsimp [B]
    rw [laurentBracket_add_right, laurentBracket_monom, laurentBracket_monom]
    simp only [and_self, ↓reduceIte, zero_add]
    rw [C_eq_monom]
    have hi : (3 : ℤ) + -2 - 1 = 0 := by norm_num
    rw [hi]; norm_num
  have hAB : laurentBracket A B = C 3 * B ^ 4 := by
    dsimp [A]
    rw [laurentBracket_sub_left, laurentBracket_self, sub_zero, laurentBracket_mul_left,
      laurentBracket_pow_left, laurentBracket_self, hbr_X3_B]
    ring
  have hAB_ne : laurentBracket A B ≠ 0 := by
    rw [hAB]
    have hC3 : (C (3 : K)) ≠ 0 := by
      intro h0
      have := congrArg (fun R : LaurentPolyY K => R.coeff (0, 0)) h0
      simp [C_eq_monom] at this
    exact mul_ne_zero hC3 (pow_ne_zero 4 hB_ne)
  have hABB : laurentBracket (laurentBracket A B) B = 0 := by
    rw [hAB, laurentBracket_C_mul_left, laurentBracket_pow_left, laurentBracket_self,
      mul_zero, mul_zero]
  have hnot_dvd : ¬ (laurentBracket A B ∣ A * B) := by
    rintro ⟨Q, hQ⟩
    have hd := congrArg dehomX hQ
    rw [map_mul, map_mul, hAB, map_mul, dehomX_C, map_pow, hdehom_B, hdehom_A] at hd
    let u : Polynomial K := 1 + Polynomial.X
    have hu2_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 (by
      intro h0
      have := congrArg (fun p : Polynomial K => p.eval 0) h0
      simp [u] at this)
    have hfactor : u ^ 2 * (u ^ 3 - 1) = u ^ 2 * (Polynomial.C 3 * u ^ 2 * dehomX Q) := by
      dsimp [u]
      linear_combination hd
    have hcanc := mul_left_cancel₀ hu2_ne hfactor
    have hev := congrArg (fun p : Polynomial K => p.eval (-1)) hcanc
    simp [u] at hev
  exact ⟨A, B, hA_ne, hB_ne, hA_hom, hB_hom, hAB_ne, hABB, hnot_dvd⟩

end HomogeneousJoseph

/-! ### 5. Unconditional `[GGV1]` Theorem 2.6 (`\label{central}`) and `esquina(3)` Direction -/

section CentralTheoremAndEsquina3

variable {K : Type*} [Field K] [CharZero K]

/-- **Unconditional `[GGV1]` Theorem 2.6 (`\label{central}`)** in `LaurentPolyY K`
(`L^{(1)} = K[x^{±1}, y]`, hence `L^{(l)} = K[x^{±1/l}, y]` under `t = x^{1/l}`):
for any `(ρ, σ)` with `gcd(ρ, σ) = 1` and `0 < ρ + σ` (`(ρ, σ) ∈ 𝔙_{>0}`), and any Laurent Keller
pair `[P, Q] = C c` (`c ≠ 0`) with `0 < v_{ρ,σ}(P)`, there exist `G₀ ∈ K[P, Q] \ {0}` and a
nonzero `(ρ, σ)`-homogeneous `F ∈ L^{(1)}` such that:
- `v_{ρ,σ}(F) = ρ + σ`, `[F, ℓ_{ρ,σ}(P)] = ℓ_{ρ,σ}(P)`, and
  `[ℓ_{ρ,σ}(G₀), ℓ_{ρ,σ}(P)] * F = ℓ_{ρ,σ}(G₀) * ℓ_{ρ,σ}(P)`;
- **(1)** if `P, Q ∈ K[x, y]`, then `F ∈ K[x, y]`;
- **(2)** `st_{ρ,σ}(P) ∼ st_{ρ,σ}(F)` or `st_{ρ,σ}(F) = (1, 1)`;
- **(3)** `en_{ρ,σ}(P) ∼ en_{ρ,σ}(F)` or `en_{ρ,σ}(F) = (1, 1)`;
- **(4)** `st_{ρ,σ}(P) ≁ (1, 1)` and `en_{ρ,σ}(P) ≁ (1, 1)` (`st.1 ≠ st.2 ∧ en.1 ≠ en.2`);
- **(5)** for `G_i = iteratedCommutator P i G₀`, `[ℓ_{ρ,σ}(G_i), ℓ_{ρ,σ}(P)] = 0` for all `i ≥ 1`. -/
theorem laurent_central_theorem {ρ σ : ℤ} (hgcd : Int.gcd ρ σ = 1) (hsum : 0 < ρ + σ)
    {P Q : LaurentPolyY K} (hvP : 0 < vWeight ρ σ P)
    {c : K} (hc : c ≠ 0) (hPQ : laurentBracket P Q = C c) :
    ∃ G₀ ∈ Algebra.adjoin K ({P, Q} : Set (LaurentPolyY K)),
      G₀ ≠ 0 ∧
      ∃ F : LaurentPolyY K,
        F ≠ 0 ∧
        IsWeightedHomog ρ σ (ρ + σ) F ∧
        vWeight ρ σ F = ρ + σ ∧
        laurentBracket F (leadForm ρ σ P) = leadForm ρ σ P ∧
        laurentBracket (leadForm ρ σ G₀) (leadForm ρ σ P) * F =
          leadForm ρ σ G₀ * leadForm ρ σ P ∧
        (IsPolynomialSupport P → IsPolynomialSupport Q → IsPolynomialSupport F) ∧
        (∀ stP enP stF enF : ℤ × ℤ,
          IsFaceEndpoints ρ σ P stP enP → IsFaceEndpoints ρ σ F stF enF →
          (CollinearOrigin stP stF ∨ stF = (1, 1)) ∧
          (CollinearOrigin enP enF ∨ enF = (1, 1))) ∧
        (∀ stP enP : ℤ × ℤ, IsFaceEndpoints ρ σ P stP enP →
          stP.1 ≠ stP.2 ∧ enP.1 ≠ enP.2) ∧
        (∀ i : ℕ, 1 ≤ i →
          laurentBracket (leadForm ρ σ (iteratedCommutator P i G₀)) (leadForm ρ σ P) = 0) := by
  have hρσ : ρ ≠ 0 ∨ σ ≠ 0 := by
    by_contra h00; push Not at h00
    rw [h00.1, h00.2] at hsum; omega
  have hP0 : P ≠ 0 := by
    intro h0; subst h0; unfold vWeight at hvP; simp at hvP
  obtain ⟨H₀, hG₀_ne, hG₀_nc, hG₀_comm2, hG₀_iter⟩ :=
    laurent_joseph_commutator_lemma hgcd hc hPQ (by omega)
  let G₀ := evalPQ P Q H₀
  have hG₀_adj : G₀ ∈ Algebra.adjoin K ({P, Q} : Set (LaurentPolyY K)) :=
    evalPQ_mem_adjoin P Q H₀
  have hLG₀_ne : leadForm ρ σ G₀ ≠ 0 := leadForm_ne_zero ρ σ hG₀_ne
  have hLP_ne : leadForm ρ σ P ≠ 0 := leadForm_ne_zero ρ σ hP0
  obtain ⟨F, hF_ne, hF_hom, hDF, hFP, hF_poly⟩ :=
    laurent_homogeneous_joseph_lemma hgcd hsum hvP hLG₀_ne hLP_ne
      (leadForm_isWeightedHomog ρ σ G₀) (leadForm_isWeightedHomog ρ σ P)
      hG₀_nc hG₀_comm2
  have hvF : vWeight ρ σ F = ρ + σ := vWeight_of_isWeightedHomog hF_ne hF_hom
  have hLF_eq : leadForm ρ σ F = F := leadForm_eq_self_of_isWeightedHomog hF_hom
  have hF_poly_PQ : IsPolynomialSupport P → IsPolynomialSupport Q → IsPolynomialSupport F := by
    intro hPp hQp
    have hG₀p : IsPolynomialSupport G₀ := isPolynomialSupport_evalPQ hPp hQp H₀
    have hLG₀p : IsPolynomialSupport (leadForm ρ σ G₀) := by
      intro p hp
      have hc := Finsupp.mem_support_iff.mp hp
      rw [coeff_leadForm] at hc
      exact hG₀p p (Finsupp.mem_support_iff.mpr fun h0 => hc (by simp [h0]))
    have hLPp : IsPolynomialSupport (leadForm ρ σ P) := by
      intro p hp
      have hc := Finsupp.mem_support_iff.mp hp
      rw [coeff_leadForm] at hc
      exact hPp p (Finsupp.mem_support_iff.mpr fun h0 => hc (by simp [h0]))
    exact hF_poly hLG₀p hLPp
  -- Items (2) and (3): endpoint alignment dichotomy from `[GGV1]` Proposition 2.4.
  have hitems23 : ∀ stP enP stF enF : ℤ × ℤ,
      IsFaceEndpoints ρ σ P stP enP → IsFaceEndpoints ρ σ F stF enF →
      (CollinearOrigin stP stF ∨ stF = (1, 1)) ∧
      (CollinearOrigin enP enF ∨ enF = (1, 1)) := by
    intro stP enP stF enF hendP hendF
    have hbr_lead : laurentBracket (leadForm ρ σ F) (leadForm ρ σ P) = leadForm ρ σ P := by
      rwa [hLF_eq]
    have h25 := faceEndpoints_laurentBracket_iff hρσ hendF hendP hendP hbr_lead
    refine ⟨?_, ?_⟩
    · by_cases hcol : CollinearOrigin stF stP
      · left
        unfold CollinearOrigin at hcol ⊢
        linarith
      · right
        have heq := h25.1.mp hcol
        have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
        exact Prod.ext (by omega) (by omega)
    · by_cases hcol : CollinearOrigin enF enP
      · left
        unfold CollinearOrigin at hcol ⊢
        linarith
      · right
        have heq := h25.2.mp hcol
        have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
        exact Prod.ext (by omega) (by omega)
  -- Item (4): `st(P) ≁ (1, 1)` and `en(P) ≁ (1, 1)`.
  have hitem4 : ∀ stP enP : ℤ × ℤ, IsFaceEndpoints ρ σ P stP enP →
      stP.1 ≠ stP.2 ∧ enP.1 ≠ enP.2 := by
    intro stP enP hendP
    obtain ⟨stF, enF, hendF⟩ := exists_isFaceEndpoints ρ σ hF_ne
    have ⟨hdich_st, hdich_en⟩ := hitems23 stP enP stF enF hendP hendF
    have hbr_lead : laurentBracket (leadForm ρ σ F) (leadForm ρ σ P) = leadForm ρ σ P := by
      rwa [hLF_eq]
    have h25 := faceEndpoints_laurentBracket_iff hρσ hendF hendP hendP hbr_lead
    rcases hendP with ⟨aP, haP, hstP_eq, bP, hbP, henP_eq, -⟩
    rcases hendF with ⟨aF, haF, hstF_eq, bF, hbF, henF_eq, -⟩
    have hwaP := leadForm_isWeightedHomog ρ σ P aP haP
    have hwbP := leadForm_isWeightedHomog ρ σ P bP hbP
    have hwaF := leadForm_isWeightedHomog ρ σ F aF haF
    have hwbF := leadForm_isWeightedHomog ρ σ F bF hbF
    rw [hvF] at hwaF hwbF
    refine ⟨?_, ?_⟩
    · intro hdiag
      have hstP1_ne : stP.1 ≠ 0 := by
        intro h0
        have haP1 : aP.1 = 0 := by have := (Prod.mk.inj hstP_eq).1; omega
        have haP2 : (aP.2 : ℤ) = 0 := by
          have := (Prod.mk.inj hstP_eq).2; omega
        unfold weight at hwaP
        rw [haP1, haP2] at hwaP
        omega
      have hstF11 : stF = (1, 1) := by
        rcases hdich_st with hcol | h11
        · unfold CollinearOrigin at hcol
          rw [hdiag] at hcol
          have hstF_diag : stF.1 = stF.2 := by
            have hstP2_ne : stP.2 ≠ 0 := hdiag ▸ hstP1_ne
            exact (mul_left_cancel₀ hstP2_ne hcol).symm
          have hw_stF : ρ * stF.1 + σ * stF.2 = ρ + σ := by
            rw [← hstF_eq]; exact hwaF
          rw [hstF_diag] at hw_stF
          have hstF2 : stF.2 = 1 :=
            mul_left_cancel₀ (show ρ + σ ≠ 0 by omega) (by linear_combination hw_stF)
          exact Prod.ext (hstF_diag.trans hstF2) hstF2
        · exact h11
      have hnot_col : ¬ CollinearOrigin stF stP := by
        apply h25.1.mpr
        rw [hstF11]
        exact Prod.ext (by omega) (by omega)
      apply hnot_col
      rw [hstF11]
      unfold CollinearOrigin; dsimp; linarith
    · intro hdiag
      have henP1_ne : enP.1 ≠ 0 := by
        intro h0
        have hbP1 : bP.1 = 0 := by have := (Prod.mk.inj henP_eq).1; omega
        have hbP2 : (bP.2 : ℤ) = 0 := by
          have := (Prod.mk.inj henP_eq).2; omega
        unfold weight at hwbP
        rw [hbP1, hbP2] at hwbP
        omega
      have henF11 : enF = (1, 1) := by
        rcases hdich_en with hcol | h11
        · unfold CollinearOrigin at hcol
          rw [hdiag] at hcol
          have henF_diag : enF.1 = enF.2 := by
            have henP2_ne : enP.2 ≠ 0 := hdiag ▸ henP1_ne
            exact (mul_left_cancel₀ henP2_ne hcol).symm
          have hw_enF : ρ * enF.1 + σ * enF.2 = ρ + σ := by
            rw [← henF_eq]; exact hwbF
          rw [henF_diag] at hw_enF
          have henF2 : enF.2 = 1 :=
            mul_left_cancel₀ (show ρ + σ ≠ 0 by omega) (by linear_combination hw_enF)
          exact Prod.ext (henF_diag.trans henF2) henF2
        · exact h11
      have hnot_col : ¬ CollinearOrigin enF enP := by
        apply h25.2.mpr
        rw [henF11]
        exact Prod.ext (by omega) (by omega)
      apply hnot_col
      rw [henF11]
      unfold CollinearOrigin; dsimp; linarith
  exact ⟨G₀, hG₀_adj, hG₀_ne, F, hF_ne, hF_hom, hvF, hFP, hDF, hF_poly_PQ,
    hitems23, hitem4, hG₀_iter⟩

/-! ### Direct Polynomial-Ring Specialization (`MvPolynomial (Fin 2) K`, Discharging `Central26`) -/

/-- Weighted `(ρ, σ)`-degree on `MvPolynomial (Fin 2) K`. -/
noncomputable def polyVWeight (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) : ℤ :=
  vWeight ρ σ (ofPoly P)

/-- `(ρ, σ)`-leading form on `MvPolynomial (Fin 2) K`. -/
noncomputable def polyLeadForm (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  toPoly (leadForm ρ σ (ofPoly P))

/-- `(ρ, σ)`-homogeneity of weight `d` on `MvPolynomial (Fin 2) K`. -/
def PolyIsWeightedHomog (ρ σ d : ℤ) (P : MvPolynomial (Fin 2) K) : Prop :=
  ∀ m ∈ P.support, ρ * (m 0 : ℤ) + σ * (m 1 : ℤ) = d

/-- Cross-product face endpoints on `MvPolynomial (Fin 2) K`. -/
def PolyFaceEndpoints (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) (st en : ℤ × ℤ) : Prop :=
  IsFaceEndpoints ρ σ (ofPoly P) st en

omit [CharZero K] in
theorem ofPoly_polyLeadForm (ρ σ : ℤ) (P : MvPolynomial (Fin 2) K) :
    ofPoly (polyLeadForm ρ σ P) = leadForm ρ σ (ofPoly P) := by
  unfold polyLeadForm
  apply ofPoly_toPoly_of_isPolynomialSupport
  intro p hp
  have hc := Finsupp.mem_support_iff.mp hp
  rw [coeff_leadForm] at hc
  exact isPolynomialSupport_ofPoly P p
    (Finsupp.mem_support_iff.mpr fun h0 => hc (by simp [h0]))

omit [CharZero K] in
theorem polyIsWeightedHomog_iff (ρ σ d : ℤ) (P : MvPolynomial (Fin 2) K) :
    PolyIsWeightedHomog ρ σ d P ↔ IsWeightedHomog ρ σ d (ofPoly P) := by
  constructor
  · intro h p hp
    have hp0 : 0 ≤ p.1 := isPolynomialSupport_ofPoly P p hp
    have hpc : (ofPoly P).coeff ((p.1.toNat : ℤ), p.2) ≠ 0 := by
      have hcast : ((p.1.toNat : ℕ) : ℤ) = p.1 := Int.toNat_of_nonneg hp0
      rw [hcast]
      exact Finsupp.mem_support_iff.mp hp
    rw [coeff_ofPoly_nat] at hpc
    have hm : xyExp p.1.toNat p.2 ∈ P.support := MvPolynomial.mem_support_iff.mpr hpc
    have hw := h _ hm
    simp only [xyExp_zero, xyExp_one] at hw
    have hcast : ((p.1.toNat : ℕ) : ℤ) = p.1 := Int.toNat_of_nonneg hp0
    unfold weight
    rw [← hcast]
    exact hw
  · intro h m hm
    have hmc : coeffXY P (m 0) (m 1) ≠ 0 := by
      unfold coeffXY
      have hd : xyExp (m 0) (m 1) = m := by
        apply Finsupp.ext; intro k; fin_cases k <;> simp
      rw [hd]
      exact MvPolynomial.mem_support_iff.mp hm
    rw [← coeff_ofPoly_nat] at hmc
    exact h ((m 0 : ℤ), m 1) (Finsupp.mem_support_iff.mpr hmc)

/-- **Unconditional `[GGV1]` Theorem 2.6 (`\label{central}`) in `MvPolynomial (Fin 2) K`**
(discharging McCrary's open Wave 34–35 target `Central26` across all `(ρ, σ) ∈ 𝔙_{>0}`):
for any characteristic-zero field `K`, `gcd(ρ, σ) = 1`, `0 < ρ + σ`, `0 < polyVWeight ρ σ P`, and
`jacobianBracket P Q = C c` (`c ≠ 0`), there exist `G₀ ∈ K[P, Q] \ {0}` and a nonzero
`(ρ, σ)`-homogeneous polynomial `F ∈ K[x, y]` of weight `ρ + σ` satisfying
`[F, ℓ(P)] = ℓ(P)`, `[ℓ(G₀), ℓ(P)] * F = ℓ(G₀) * ℓ(P)`, the endpoint alignment dichotomy, and
`st(P).1 ≠ st(P).2 ∧ en(P).1 ≠ en(P).2` (which coincides with `y`-extremal `StEn` whenever
`ρ > 0`). -/
theorem polynomial_central_theorem {ρ σ : ℤ} (hgcd : Int.gcd ρ σ = 1) (hsum : 0 < ρ + σ)
    {P Q : MvPolynomial (Fin 2) K} (hvP : 0 < polyVWeight ρ σ P)
    {c : K} (hc : c ≠ 0) (hPQ : jacobianBracket P Q = MvPolynomial.C c) :
    ∃ G₀ ∈ Algebra.adjoin K ({P, Q} : Set (MvPolynomial (Fin 2) K)),
      G₀ ≠ 0 ∧
      ∃ F : MvPolynomial (Fin 2) K,
        F ≠ 0 ∧
        PolyIsWeightedHomog ρ σ (ρ + σ) F ∧
        jacobianBracket F (polyLeadForm ρ σ P) = polyLeadForm ρ σ P ∧
        jacobianBracket (polyLeadForm ρ σ G₀) (polyLeadForm ρ σ P) * F =
          polyLeadForm ρ σ G₀ * polyLeadForm ρ σ P ∧
        (∀ stP enP : ℤ × ℤ, PolyFaceEndpoints ρ σ P stP enP →
          stP.1 ≠ stP.2 ∧ enP.1 ≠ enP.2) := by
  have hPQ_L : laurentBracket (ofPoly P) (ofPoly Q) = C c := by
    rw [← ofPoly_jacobianBracket, hPQ, ofPoly_C]
  obtain ⟨H₀, hG₀L_ne, hG₀L_nc, hG₀L_comm2, -⟩ :=
    laurent_joseph_commutator_lemma hgcd hc hPQ_L (by unfold polyVWeight at hvP; omega)
  have hof_aeval : ∀ H : MvPolynomial (Fin 2) K,
      ofPoly (MvPolynomial.aeval ![P, Q] H) = evalPQ (ofPoly P) (ofPoly Q) H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C, evalPQ_C]
      exact ofPoly_C r
    | add A B ihA ihB =>
      rw [map_add, map_add, map_add, ihA, ihB]
    | mul_X A i ihA =>
      rw [map_mul, map_mul, map_mul, ihA]
      fin_cases i
      · dsimp; rw [MvPolynomial.aeval_X, evalPQ_X_zero]; rfl
      · dsimp; rw [MvPolynomial.aeval_X, evalPQ_X_one]; rfl
  have hadj_aeval : ∀ H : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval ![P, Q] H ∈
        Algebra.adjoin K ({P, Q} : Set (MvPolynomial (Fin 2) K)) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C]
      exact Subalgebra.algebraMap_mem _ r
    | add A B ihA ihB =>
      rw [map_add]; exact Subalgebra.add_mem _ ihA ihB
    | mul_X A i ihA =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ ihA ?_
      fin_cases i
      · dsimp; rw [MvPolynomial.aeval_X]; exact Algebra.subset_adjoin (by simp)
      · dsimp; rw [MvPolynomial.aeval_X]; exact Algebra.subset_adjoin (by simp)
  let G₀ : MvPolynomial (Fin 2) K := MvPolynomial.aeval ![P, Q] H₀
  have hof_G₀ : ofPoly G₀ = evalPQ (ofPoly P) (ofPoly Q) H₀ := hof_aeval H₀
  have hG₀_adj : G₀ ∈ Algebra.adjoin K ({P, Q} : Set (MvPolynomial (Fin 2) K)) := hadj_aeval H₀
  have hG₀_ne : G₀ ≠ 0 := fun h0 => hG₀L_ne (by rw [← hof_G₀, h0, map_zero])
  have hP_ne : ofPoly P ≠ 0 := by
    intro h0; unfold polyVWeight at hvP; rw [h0] at hvP; unfold vWeight at hvP; simp at hvP
  obtain ⟨FL, hFL_ne, hFL_hom, hDF_L, hFP_L, hFL_poly⟩ :=
    laurent_homogeneous_joseph_lemma hgcd hsum hvP
      (leadForm_ne_zero ρ σ hG₀L_ne) (leadForm_ne_zero ρ σ hP_ne)
      (leadForm_isWeightedHomog ρ σ _) (leadForm_isWeightedHomog ρ σ _)
      hG₀L_nc hG₀L_comm2
  have hFL_supp : IsPolynomialSupport FL := by
    apply hFL_poly
    · intro p hp
      have hcL := Finsupp.mem_support_iff.mp hp
      rw [coeff_leadForm, ← hof_G₀] at hcL
      exact isPolynomialSupport_ofPoly G₀ p
        (Finsupp.mem_support_iff.mpr fun h0 => hcL (by simp [h0]))
    · intro p hp
      have hcL := Finsupp.mem_support_iff.mp hp
      rw [coeff_leadForm] at hcL
      exact isPolynomialSupport_ofPoly P p
        (Finsupp.mem_support_iff.mpr fun h0 => hcL (by simp [h0]))
  let F : MvPolynomial (Fin 2) K := toPoly FL
  have hof_F : ofPoly F = FL := ofPoly_toPoly_of_isPolynomialSupport hFL_supp
  have hF_ne : F ≠ 0 := fun h0 => hFL_ne (by rw [← hof_F, h0, map_zero])
  have hF_hom : PolyIsWeightedHomog ρ σ (ρ + σ) F := by
    rw [polyIsWeightedHomog_iff, hof_F]; exact hFL_hom
  have hFP : jacobianBracket F (polyLeadForm ρ σ P) = polyLeadForm ρ σ P := by
    apply ofPoly_injective
    rw [ofPoly_jacobianBracket, hof_F, ofPoly_polyLeadForm, hFP_L]
  have hDF : jacobianBracket (polyLeadForm ρ σ G₀) (polyLeadForm ρ σ P) * F =
      polyLeadForm ρ σ G₀ * polyLeadForm ρ σ P := by
    apply ofPoly_injective
    rw [map_mul, map_mul, ofPoly_jacobianBracket, ofPoly_polyLeadForm, ofPoly_polyLeadForm,
      hof_G₀, hof_F, hDF_L]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hitem4, -⟩ :=
    laurent_central_theorem hgcd hsum hvP hc hPQ_L
  exact ⟨G₀, hG₀_adj, hG₀_ne, F, hF_ne, hF_hom, hFP, hDF, hitem4⟩

/-! ### Unconditional `[GGV1]` Proposition 8.2(3) (`esquina(3)`) Direction Determination -/

/-- **Unconditional `[GGV1]` Proposition 8.2(3) (`esquina(3)`) direction determination**:
for any Laurent Keller pair `[P, Q] = C c` (`c ≠ 0`) in `L^{(1)} = K[x^{±1}, y]`, any integer
`m ≥ 1`, and any `(a', b') ∈ ℤ × ℤ` satisfying the aligned-case bounds `0 ≤ b' < 3`,
`0 < 8 * b' - 3 * a'`, and `4 * b' - a' < 4`, if `(ρ₂, σ₂) = primDir (8 - a', 3 - b')` is the
outward face direction of `P` with endpoints `st_{ρ₂,σ₂}(P) = (8 m, 3 m)` and
`en_{ρ₂,σ₂}(P) = (m a', m b')`, then `(a', b') ∈ {(5, 2), (2, 1), (-1, 0)}` and
`(ρ₂, σ₂) = (-1, 3)` — with **zero** carried `central` or non-monomial premises. -/
theorem esquina3_direction_unconditional {P Q : LaurentPolyY K} {c : K} (hc : c ≠ 0)
    (hPQ : laurentBracket P Q = C c)
    {m a' b' : ℤ} (hm : 1 ≤ m) (hb0 : 0 ≤ b') (hb3 : b' < 3)
    (h1 : 0 < 8 * b' - 3 * a') (h2 : 4 * b' - a' < 4)
    (hendP : IsFaceEndpoints (primDir (8 - a', 3 - b')).1 (primDir (8 - a', 3 - b')).2
      P (8 * m, 3 * m) (m * a', m * b')) :
    (a' = 5 ∧ b' = 2 ∨ a' = 2 ∧ b' = 1 ∨ a' = -1 ∧ b' = 0) ∧
      primDir (8 - a', 3 - b') = (-1, 3) := by
  have hb_cases : b' = 2 ∨ b' = 1 ∨ b' = 0 := by omega
  rcases hb_cases with rfl | rfl | rfl
  · have ha5 : a' = 5 := by omega
    subst ha5
    exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩
  · have ha_12 : a' = 1 ∨ a' = 2 := by omega
    rcases ha_12 with rfl | rfl
    · -- Exclude `(a', b') = (1, 1)` via Theorem 2.6(4) at `(ρ₂, σ₂) = (-2, 7)`.
      exfalso
      have hdir : primDir (8 - 1, 3 - 1) = (-2, 7) := by decide
      rw [hdir] at hendP
      rcases hendP with ⟨aP, haP, hstP, bP, hbP, henP, hbndP⟩
      have hvP_eq : vWeight (-2) 7 P = 5 * m := by
        have hw := leadForm_isWeightedHomog (-2) 7 P bP hbP
        unfold weight at hw
        have hb1 : bP.1 = m * 1 := (Prod.mk.inj henP).1
        have hb2 : (bP.2 : ℤ) = m * 1 := (Prod.mk.inj henP).2
        linarith
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hitem4, -⟩ :=
        laurent_central_theorem (ρ := -2) (σ := 7) (by decide) (by decide)
          (by linarith : 0 < vWeight (-2) 7 P) hc hPQ
      have hnot_diag := hitem4 (8 * m, 3 * m) (m * 1, m * 1)
        ⟨aP, haP, hstP, bP, hbP, henP, hbndP⟩
      exact hnot_diag.2 rfl
    · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by decide⟩
  · have ha_cases : a' = -1 ∨ a' = -2 ∨ a' = -3 := by omega
    rcases ha_cases with rfl | rfl | rfl
    · exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), by decide⟩
    · -- Exclude `(a', b') = (-2, 0)` via Theorem 2.6(2)(3) + Remark 2.5 at `(ρ₂, σ₂) = (-3, 10)`.
      exfalso
      have hdir : primDir (8 - -2, 3 - 0) = (-3, 10) := by decide
      rw [hdir] at hendP
      have hvP_pos : 0 < vWeight (-3) 10 P := by
        rcases hendP with ⟨aP, haP, hstP, -⟩
        have hw := leadForm_isWeightedHomog (-3) 10 P aP haP
        unfold weight at hw
        have ha1 : aP.1 = 8 * m := (Prod.mk.inj hstP).1
        have ha2 : (aP.2 : ℤ) = 3 * m := (Prod.mk.inj hstP).2
        linarith
      obtain ⟨_, _, _, F, hF_ne, hF_hom, _, hFP, _, _, hitems23, _, -⟩ :=
        laurent_central_theorem (ρ := -3) (σ := 10) (by decide) (by decide) hvP_pos hc hPQ
      obtain ⟨stF, enF, hendF⟩ := exists_isFaceEndpoints (-3) 10 hF_ne
      have ⟨hdich_st, hdich_en⟩ := hitems23 (8 * m, 3 * m) (m * -2, m * 0) stF enF hendP hendF
      rcases hendF with ⟨aF, haF, hstF_eq, bF, hbF, henF_eq, hbndF⟩
      have hLF : leadForm (-3) 10 F = F := leadForm_eq_self_of_isWeightedHomog hF_hom
      rw [hLF] at haF hbF hbndF
      have hwaF : -3 * stF.1 + 10 * stF.2 = 7 := by
        rw [← hstF_eq]; exact hF_hom aF haF
      have hwbF : -3 * enF.1 + 10 * enF.2 = 7 := by
        rw [← henF_eq]; exact hF_hom bF hbF
      have hstF11 : stF = (1, 1) := by
        rcases hdich_st with hcol | h11
        · exfalso
          unfold CollinearOrigin at hcol
          dsimp only at hcol
          have hcol' : 8 * stF.2 = 3 * stF.1 := by
            apply mul_left_cancel₀ (show m ≠ 0 by omega)
            linear_combination hcol
          omega
        · exact h11
      -- `ℓ_{-3,10}(P)` has endpoints `(8 m, 3 m) ≠ (-2 m, 0)`, so `F` is not a monomial!
      have hendLP : IsFaceEndpoints (-3) 10 (leadForm (-3) 10 P) (8 * m, 3 * m) (m * -2, m * 0) := by
        have hLL : leadForm (-3) 10 (leadForm (-3) 10 P) = leadForm (-3) 10 P :=
          leadForm_eq_self_of_isWeightedHomog (leadForm_isWeightedHomog (-3) 10 P)
        simpa [IsFaceEndpoints, hLL] using hendP
      have hF_nonmon : stF ≠ enF :=
        not_monomial_of_laurentBracket_eq_right (Or.inl (by decide)) (by decide)
          hF_hom (leadForm_isWeightedHomog (-3) 10 P) hFP
          ⟨aF, by rwa [hLF], hstF_eq, bF, by rwa [hLF], henF_eq, by rwa [hLF]⟩
          hendLP (fun heq => by have := (Prod.mk.inj heq).2; omega)
      have henF_ne11 : enF ≠ (1, 1) := fun h => hF_nonmon (hstF11.trans h.symm)
      have hcol_en : CollinearOrigin (m * -2, m * 0) enF := hdich_en.resolve_right henF_ne11
      unfold CollinearOrigin at hcol_en
      dsimp only at hcol_en
      have henF2_0 : enF.2 = 0 := by nlinarith
      rw [henF2_0] at hwbF
      omega
    · -- Exclude `(a', b') = (-3, 0)` via Theorem 2.6(2)(3) + Remark 2.5 at `(ρ₂, σ₂) = (-3, 11)`.
      exfalso
      have hdir : primDir (8 - -3, 3 - 0) = (-3, 11) := by decide
      rw [hdir] at hendP
      have hvP_pos : 0 < vWeight (-3) 11 P := by
        rcases hendP with ⟨aP, haP, hstP, -⟩
        have hw := leadForm_isWeightedHomog (-3) 11 P aP haP
        unfold weight at hw
        have ha1 : aP.1 = 8 * m := (Prod.mk.inj hstP).1
        have ha2 : (aP.2 : ℤ) = 3 * m := (Prod.mk.inj hstP).2
        linarith
      obtain ⟨_, _, _, F, hF_ne, hF_hom, _, hFP, _, _, hitems23, _, -⟩ :=
        laurent_central_theorem (ρ := -3) (σ := 11) (by decide) (by decide) hvP_pos hc hPQ
      obtain ⟨stF, enF, hendF⟩ := exists_isFaceEndpoints (-3) 11 hF_ne
      have ⟨hdich_st, hdich_en⟩ := hitems23 (8 * m, 3 * m) (m * -3, m * 0) stF enF hendP hendF
      rcases hendF with ⟨aF, haF, hstF_eq, bF, hbF, henF_eq, hbndF⟩
      have hLF : leadForm (-3) 11 F = F := leadForm_eq_self_of_isWeightedHomog hF_hom
      rw [hLF] at haF hbF hbndF
      have hwaF : -3 * stF.1 + 11 * stF.2 = 8 := by
        rw [← hstF_eq]; exact hF_hom aF haF
      have hwbF : -3 * enF.1 + 11 * enF.2 = 8 := by
        rw [← henF_eq]; exact hF_hom bF hbF
      have hstF11 : stF = (1, 1) := by
        rcases hdich_st with hcol | h11
        · exfalso
          unfold CollinearOrigin at hcol
          dsimp only at hcol
          have hcol' : 8 * stF.2 = 3 * stF.1 := by
            apply mul_left_cancel₀ (show m ≠ 0 by omega)
            linear_combination hcol
          omega
        · exact h11
      have hendLP : IsFaceEndpoints (-3) 11 (leadForm (-3) 11 P) (8 * m, 3 * m) (m * -3, m * 0) := by
        have hLL : leadForm (-3) 11 (leadForm (-3) 11 P) = leadForm (-3) 11 P :=
          leadForm_eq_self_of_isWeightedHomog (leadForm_isWeightedHomog (-3) 11 P)
        simpa [IsFaceEndpoints, hLL] using hendP
      have hF_nonmon : stF ≠ enF :=
        not_monomial_of_laurentBracket_eq_right (Or.inl (by decide)) (by decide)
          hF_hom (leadForm_isWeightedHomog (-3) 11 P) hFP
          ⟨aF, by rwa [hLF], hstF_eq, bF, by rwa [hLF], henF_eq, by rwa [hLF]⟩
          hendLP (fun heq => by have := (Prod.mk.inj heq).2; omega)
      have henF_ne11 : enF ≠ (1, 1) := fun h => hF_nonmon (hstF11.trans h.symm)
      have hcol_en : CollinearOrigin (m * -3, m * 0) enF := hdich_en.resolve_right henF_ne11
      unfold CollinearOrigin at hcol_en
      dsimp only at hcol_en
      have henF2_0 : enF.2 = 0 := by nlinarith
      rw [henF2_0] at hwbF
      omega

end CentralTheoremAndEsquina3


/-! ### Retained companion bracket and endpoint facts

These previously formalized statements retain their original result namespace.
Their present callers do not require them through the generic Core algebra.
-/

namespace LaurentPolyY

open TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

section BracketCompanion

variable {K : Type*} [CommRing K]

@[simp]
theorem laurentBracket_one_left (Q : LaurentPolyY K) : laurentBracket 1 Q = 0 :=
  laurentBracket_C_left 1 Q

end BracketCompanion

section FaceEndpoints

variable {K : Type*} [Field K]

/-- Uniqueness of `st_{ρ,σ}(P)` and `en_{ρ,σ}(P)` for **all** `(ρ, σ) ≠ (0, 0)` (including
`(0, 1)` and `(1, 0)`). -/
theorem isFaceEndpoints_unique {ρ σ : ℤ} (hρσ : ρ ≠ 0 ∨ σ ≠ 0)
    {P : LaurentPolyY K} {st₁ en₁ st₂ en₂ : ℤ × ℤ}
    (h₁ : IsFaceEndpoints ρ σ P st₁ en₁) (h₂ : IsFaceEndpoints ρ σ P st₂ en₂) :
    st₁ = st₂ ∧ en₁ = en₂ := by
  rcases h₁ with ⟨a₁, ha₁, rfl, b₁, hb₁, rfl, hbound₁⟩
  rcases h₂ with ⟨a₂, ha₂, rfl, b₂, hb₂, rfl, hbound₂⟩
  have hhom := leadForm_isWeightedHomog ρ σ P
  have hca : cross ρ σ a₁ = cross ρ σ a₂ :=
    le_antisymm (hbound₁ a₂ ha₂).1 (hbound₂ a₁ ha₁).1
  have hcb : cross ρ σ b₁ = cross ρ σ b₂ :=
    le_antisymm (hbound₂ b₁ hb₁).2 (hbound₁ b₂ hb₂).2
  have ha_eq : a₁ = a₂ :=
    eq_of_weight_eq_of_cross_eq hρσ ((hhom a₁ ha₁).trans (hhom a₂ ha₂).symm) hca
  have hb_eq : b₁ = b₂ :=
    eq_of_weight_eq_of_cross_eq hρσ ((hhom b₁ hb₁).trans (hhom b₂ hb₂).symm) hcb
  rw [ha_eq, hb_eq]
  exact ⟨rfl, rfl⟩

/-- When `ρ > 0`, `[GGV1]`'s cross-product ordering on any `(ρ, σ)`-face coincides identically
with `y`-exponent (`p.2`) ordering. -/
theorem isFaceEndpoints_iff_yExtremal_of_rho_pos {ρ σ : ℤ} (hρ : 0 < ρ)
    (P : LaurentPolyY K) (st en : ℤ × ℤ) :
    IsFaceEndpoints ρ σ P st en ↔
      ∃ p_st ∈ (leadForm ρ σ P).coeff.support,
        (p_st.1, (p_st.2 : ℤ)) = st ∧
        ∃ p_en ∈ (leadForm ρ σ P).coeff.support,
          (p_en.1, (p_en.2 : ℤ)) = en ∧
          ∀ p ∈ (leadForm ρ σ P).coeff.support,
            p_st.2 ≤ p.2 ∧ p.2 ≤ p_en.2 := by
  have hhom := leadForm_isWeightedHomog ρ σ P
  have hcmp : ∀ {p q : ℤ × ℕ}, p ∈ (leadForm ρ σ P).coeff.support →
      q ∈ (leadForm ρ σ P).coeff.support → (cross ρ σ p ≤ cross ρ σ q ↔ p.2 ≤ q.2) := by
    intro p q hp hq
    have hwp := hhom p hp
    have hwq := hhom q hq
    unfold weight at hwp hwq
    unfold cross
    have hid : ρ * ((ρ * (q.2 : ℤ) - σ * q.1) - (ρ * (p.2 : ℤ) - σ * p.1)) =
        (ρ ^ 2 + σ ^ 2) * ((q.2 : ℤ) - (p.2 : ℤ)) := by
      linear_combination -σ * (hwq.trans hwp.symm)
    have hpos : 0 < ρ ^ 2 + σ ^ 2 := by
      have : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      have : 0 ≤ σ ^ 2 := sq_nonneg σ
      linarith
    constructor
    · intro hle
      have hnonneg : 0 ≤ (ρ ^ 2 + σ ^ 2) * ((q.2 : ℤ) - (p.2 : ℤ)) := by
        rw [← hid]; exact mul_nonneg (le_of_lt hρ) (by linarith)
      have hq2 : (p.2 : ℤ) ≤ (q.2 : ℤ) := by nlinarith
      exact_mod_cast hq2
    · intro hle
      have hq2 : (p.2 : ℤ) ≤ (q.2 : ℤ) := by exact_mod_cast hle
      have hnonneg : 0 ≤ ρ * ((ρ * (q.2 : ℤ) - σ * q.1) - (ρ * (p.2 : ℤ) - σ * p.1)) := by
        rw [hid]; exact mul_nonneg (le_of_lt hpos) (by linarith)
      nlinarith
  constructor
  · rintro ⟨a, ha, rfl, b, hb, rfl, hbnd⟩
    exact ⟨a, ha, rfl, b, hb, rfl, fun p hp =>
      ⟨(hcmp ha hp).mp (hbnd p hp).1, (hcmp hp hb).mp (hbnd p hp).2⟩⟩
  · rintro ⟨a, ha, rfl, b, hb, rfl, hbnd⟩
    exact ⟨a, ha, rfl, b, hb, rfl, fun p hp =>
      ⟨(hcmp ha hp).mpr (hbnd p hp).1, (hcmp hp hb).mpr (hbnd p hp).2⟩⟩


variable [CharZero K]

/-- **`[GGV1]` Proposition 2.3 (`extremosalineados`)**: if `(ρ, σ) ≠ (0, 0)` and
`[ℓ_{ρ,σ}(P), ℓ_{ρ,σ}(Q)] = 0` in characteristic zero, then `st_{ρ,σ}(P) ∼ st_{ρ,σ}(Q)` and
`en_{ρ,σ}(P) ∼ en_{ρ,σ}(Q)`. -/
theorem faceEndpoints_collinear_of_bracket_eq_zero {ρ σ : ℤ} (hρσ : ρ ≠ 0 ∨ σ ≠ 0)
    {P Q : LaurentPolyY K} {stP enP stQ enQ : ℤ × ℤ}
    (hP : IsFaceEndpoints ρ σ P stP enP) (hQ : IsFaceEndpoints ρ σ Q stQ enQ)
    (hbr0 : laurentBracket (leadForm ρ σ P) (leadForm ρ σ Q) = 0) :
    CollinearOrigin stP stQ ∧ CollinearOrigin enP enQ := by
  rcases hP with ⟨aP, haP, rfl, bP, hbP, rfl, hbndP⟩
  rcases hQ with ⟨aQ, haQ, rfl, bQ, hbQ, rfl, hbndQ⟩
  have hhomP := leadForm_isWeightedHomog ρ σ P
  have hhomQ := leadForm_isWeightedHomog ρ σ Q
  let LP := leadForm ρ σ P
  let LQ := leadForm ρ σ Q
  have hbr_sum : laurentBracket LP LQ = ∑ p ∈ LP.coeff.support, ∑ q ∈ LQ.coeff.support,
      laurentBracket (monom p.1 p.2 (LP.coeff p)) (monom q.1 q.2 (LQ.coeff q)) := by
    conv_lhs => rw [eq_sum_support LP, eq_sum_support LQ]
    rw [laurentBracket_sum_left]
    refine Finset.sum_congr rfl fun p _ => laurentBracket_sum_right _ _ _
  have eval_extremal : ∀ (p₀ q₀ : ℤ × ℕ),
      p₀ ∈ LP.coeff.support → q₀ ∈ LQ.coeff.support →
      (∀ p ∈ LP.coeff.support, ∀ q ∈ LQ.coeff.support,
        cross ρ σ p + cross ρ σ q = cross ρ σ p₀ + cross ρ σ q₀ → p = p₀ ∧ q = q₀) →
      p₀.1 * (q₀.2 : ℤ) = (p₀.2 : ℤ) * q₀.1 := by
    intro p₀ q₀ hp₀ hq₀ huniq
    by_contra hne
    have hjnot0 : ¬ (p₀.2 = 0 ∧ q₀.2 = 0) := by
      rintro ⟨hp2, hq2⟩; apply hne; simp [hp2, hq2]
    have hcoeff0 : (laurentBracket LP LQ).coeff (p₀.1 + q₀.1 - 1, p₀.2 + q₀.2 - 1) = 0 := by
      rw [hbr0]; rfl
    rw [hbr_sum, coeff_sum, Finset.sum_eq_single p₀] at hcoeff0
    · rw [coeff_sum, Finset.sum_eq_single q₀] at hcoeff0
      · simp only [laurentBracket_monom, hjnot0, ↓reduceIte, coeff_monom_same] at hcoeff0
        have hdet_ne : ((p₀.1 * (q₀.2 : ℤ) - (p₀.2 : ℤ) * q₀.1 : ℤ) : K) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr hne
        have hcP : LP.coeff p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀
        have hcQ : LQ.coeff q₀ ≠ 0 := Finsupp.mem_support_iff.mp hq₀
        exact mul_ne_zero hdet_ne (mul_ne_zero hcP hcQ) hcoeff0
      · intro q hq hqq₀
        rw [laurentBracket_monom]
        split_ifs with hj0
        · simp
        · have hne_pt : (p₀.1 + q.1 - 1, p₀.2 + q.2 - 1) ≠
              (p₀.1 + q₀.1 - 1, p₀.2 + q₀.2 - 1) := by
            intro heq
            have h1 : p₀.1 + q.1 - 1 = p₀.1 + q₀.1 - 1 := (Prod.mk.inj heq).1
            have h2 : p₀.2 + q.2 - 1 = p₀.2 + q₀.2 - 1 := (Prod.mk.inj heq).2
            have hj12 : 1 ≤ p₀.2 + q.2 := by omega
            have hj12' : 1 ≤ p₀.2 + q₀.2 := by omega
            exact hqq₀ (Prod.ext (by omega) (by omega))
          simp [coeff_monom, hne_pt]
      · intro hn; exact absurd hq₀ hn
    · intro p hp hpp₀
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [laurentBracket_monom]
      split_ifs with hj0
      · simp
      · have hne_pt : (p.1 + q.1 - 1, p.2 + q.2 - 1) ≠
            (p₀.1 + q₀.1 - 1, p₀.2 + q₀.2 - 1) := by
          intro heq
          have h1 : p.1 + q.1 - 1 = p₀.1 + q₀.1 - 1 := (Prod.mk.inj heq).1
          have h2 : p.2 + q.2 - 1 = p₀.2 + q₀.2 - 1 := (Prod.mk.inj heq).2
          have hj12 : 1 ≤ p.2 + q.2 := by omega
          have hj12' : 1 ≤ p₀.2 + q₀.2 := by omega
          have hsum_eq : p + q = p₀ + q₀ :=
            Prod.ext (show p.1 + q.1 = p₀.1 + q₀.1 by omega)
              (show p.2 + q.2 = p₀.2 + q₀.2 by omega)
          have hcr : cross ρ σ p + cross ρ σ q = cross ρ σ p₀ + cross ρ σ q₀ := by
            rw [← cross_add, ← cross_add, hsum_eq]
          exact hpp₀ (huniq p hp q hq hcr).1
        simp [coeff_monom, hne_pt]
    · intro hn; exact absurd hp₀ hn
  refine ⟨eval_extremal aP aQ haP haQ fun p hp q hq hsum => ?_,
    eval_extremal bP bQ hbP hbQ fun p hp q hq hsum => ?_⟩
  · have h1 := (hbndP p hp).1; have h2 := (hbndQ q hq).1
    exact ⟨eq_of_weight_eq_of_cross_eq hρσ ((hhomP p hp).trans (hhomP aP haP).symm) (by linarith),
      eq_of_weight_eq_of_cross_eq hρσ ((hhomQ q hq).trans (hhomQ aQ haQ).symm) (by linarith)⟩
  · have h1 := (hbndP p hp).2; have h2 := (hbndQ q hq).2
    exact ⟨eq_of_weight_eq_of_cross_eq hρσ ((hhomP p hp).trans (hhomP bP hbP).symm) (by linarith),
      eq_of_weight_eq_of_cross_eq hρσ ((hhomQ q hq).trans (hhomQ bQ hbQ).symm) (by linarith)⟩

end FaceEndpoints

end LaurentPolyY

end TruthMines.JacobianConjecture
