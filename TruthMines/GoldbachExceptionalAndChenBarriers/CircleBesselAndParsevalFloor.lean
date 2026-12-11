import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.GoldbachExceptionalAndChenBarriers.CoprimeSieveAndSingularSeries

/-!
# Circle-Method Bessel–Parseval Exceptional-Set Reductions and Square-Root Minor-Arc Barriers

This module formalizes the circle-method reduction and structural minor-arc obstructions underlying
recent binary Goldbach exceptional-set bounds (Montgomery–Vaughan 1975; Pintz 2023; Pintz &
Althöfer, `arXiv:2610.15559`, October 11, 2026):

1. **Proper Prime-Power Contamination Isolation on Goldbach Exceptions
   (`vonMangoldt_support_on_exception_forces_proper_prime_power`)**:
   On any integer `n` with `¬ IsGoldbachSum n`, every binary decomposition `u + v = n` into prime
   powers (`u = p₁^{k₁}`, `v = p₂^{k₂}` with `k₁, k₂ ≥ 1`) forces `k₁ ≥ 2 ∨ k₂ ≥ 2` (justifying
   Pintz–Althöfer eq. (4.15)).
2. **Bessel–Parseval Exceptional-Set Cardinality & Minor-Arc `L^∞ × L^2` Factorization
   (`bessel_exceptional_card_bound`, `minor_arc_fourth_moment_bound`,
   `major_arc_difference_of_squares_l2_bound`, `dyadic_exceptional_telescoping`)**:
   Rigorous finite-measure versions of Pintz–Althöfer eqs. (3.2), (3.3), (4.8), and dyadic
   interval summation.
3. **Dual Square-Root (`X^{1/2}`) Minor-Arc Floor Barriers
   (`disjoint_major_arcs_minor_spike_gt_sqrt_two_mul_sqrt`,
   `minor_arc_parseval_sup_sq_lower_bound`)**:
   - Under any pairwise-disjoint major-arc decomposition `2 P^2 < X` (Pintz–Althöfer §§2–3 & §4.3),
     the minor-arc rational-denominator bound `X / P` in eq. (3.3) satisfies
     `X / P > √(2 X) = √2 · X^{1/2}`: no `L^∞ × L^2` minor-arc split with disjoint major arcs can
     push the `X / P` exceptional-set term below the `X^{1/2}` square-root barrier.
   - Independently, on any positive-measure minor-arc set `𝔪` carrying Parseval prime mass `M₂ > 0`,
     every uniform minor-arc bound `S_max` satisfies `S_max^2 ≥ M₂ / μ(𝔪)`.
-/

namespace TruthMines.GoldbachExceptionalAndChenBarriers

/-- `u` lies in the support `{p^k : p prime, k ≥ 1}` of the von Mangoldt function `Λ`. -/
def IsPrimePowerNat (u : ℕ) : Prop :=
  ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ u = p ^ k

/-- `u` is a *proper* prime power `p^k` (`p` prime, `k ≥ 2`). -/
def IsProperPrimePowerNat (u : ℕ) : Prop :=
  ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ u = p ^ k

/-- **Proper Prime-Power Isolation on Goldbach Exceptions** (Pintz–Althöfer eq. (4.15)): if `n` is
not a sum of two primes, then every nonzero term `Λ(u) Λ(v)` in `R_Λ(n) = ∑_{u+v=n} Λ(u) Λ(v)`
involves at least one proper prime power `p^k` with `k ≥ 2`. -/
theorem vonMangoldt_support_on_exception_forces_proper_prime_power
    {n u v : ℕ} (hex : ¬ IsGoldbachSum n) (hsum : u + v = n)
    (hu : IsPrimePowerNat u) (hv : IsPrimePowerNat v) :
    IsProperPrimePowerNat u ∨ IsProperPrimePowerNat v := by
  rcases hu with ⟨p₁, k₁, hp₁, hk₁, rfl⟩
  rcases hv with ⟨p₂, k₂, hp₂, hk₂, rfl⟩
  by_cases h1 : 2 ≤ k₁
  · exact Or.inl ⟨p₁, k₁, hp₁, h1, rfl⟩
  · by_cases h2 : 2 ≤ k₂
    · exact Or.inr ⟨p₂, k₂, hp₂, h2, rfl⟩
    · have hk₁_eq : k₁ = 1 := by omega
      have hk₂_eq : k₂ = 1 := by omega
      subst hk₁_eq hk₂_eq
      simp only [pow_one] at hsum
      exact False.elim (hex ⟨p₁, p₂, hp₁, hp₂, hsum⟩)

/-- **Bessel Exceptional-Set Cardinality Bound** (Pintz–Althöfer §§3 & 4.4): if `E ⊆ U` is any
finite set of Goldbach exceptions on which the major-arc model satisfies `|v(n)| ≥ M` and the
representation error (zero for primes, or `O(√X log^3 X)` for `R_Λ`) satisfies `|R(n)| ≤ η < M`,
then `|E| · (M - η)^2 ≤ ∑_{n ∈ U} (R(n) - v(n))^2`. -/
theorem bessel_exceptional_card_bound {E U : Finset ℕ} (hEU : E ⊆ U)
    (R v : ℕ → ℝ) {M η : ℝ} (hηM : η ≤ M)
    (hv_lo : ∀ n ∈ E, M ≤ |v n|) (hR_hi : ∀ n ∈ E, |R n| ≤ η) :
    (E.card : ℝ) * (M - η) ^ 2 ≤ ∑ n ∈ U, (R n - v n) ^ 2 := by
  have hpoint : ∀ n ∈ E, (M - η) ^ 2 ≤ (R n - v n) ^ 2 := by
    intro n hn
    have h1 : M - η ≤ |v n| - |R n| := by linarith [hv_lo n hn, hR_hi n hn]
    have h2 : |v n| - |R n| ≤ |v n - R n| := abs_sub_abs_le_abs_sub (v n) (R n)
    have h3 : 0 ≤ M - η := by linarith
    have h4 : M - η ≤ |R n - v n| := by
      rw [abs_sub_comm]
      exact le_trans h1 h2
    have hsq : (M - η) ^ 2 ≤ |R n - v n| ^ 2 :=
      pow_le_pow_left₀ h3 h4 2
    simpa [sq_abs] using hsq
  calc
    (E.card : ℝ) * (M - η) ^ 2
        = ∑ _n ∈ E, (M - η) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ E, (R n - v n) ^ 2 := Finset.sum_le_sum hpoint
    _ ≤ ∑ n ∈ U, (R n - v n) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hEU (fun n _ _ => sq_nonneg _)

/-- **Minor-Arc `L^∞ × L^2` Fourth-Moment Factorization** (Pintz–Althöfer eq. (3.2)): for any
non-negative quadrature/circle weights `μ ≥ 0` on `Ω`, minor-arc subset `𝔪 ⊆ Ω`, and uniform
minor-arc bound `|S(α)| ≤ S_max` on `𝔪`,
`∑_{α ∈ 𝔪} μ(α) S(α)^4 ≤ S_max^2 · ∑_{α ∈ Ω} μ(α) S(α)^2`. -/
theorem minor_arc_fourth_moment_bound {α : Type*} [DecidableEq α]
    {𝔪 Ω : Finset α} (hsub : 𝔪 ⊆ Ω) (μ S : α → ℝ) {S_max : ℝ}
    (hμ : ∀ x ∈ Ω, 0 ≤ μ x) (_hS_max : 0 ≤ S_max)
    (hsup : ∀ x ∈ 𝔪, |S x| ≤ S_max) :
    ∑ x ∈ 𝔪, μ x * S x ^ 4 ≤ S_max ^ 2 * ∑ x ∈ Ω, μ x * S x ^ 2 := by
  calc
    ∑ x ∈ 𝔪, μ x * S x ^ 4
        ≤ ∑ x ∈ 𝔪, S_max ^ 2 * (μ x * S x ^ 2) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hsq : S x ^ 2 ≤ S_max ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg (S x)) (hsup x hx) 2
            simpa [sq_abs] using this
          have hμx : 0 ≤ μ x := hμ x (hsub hx)
          have h4 : S x ^ 4 = S x ^ 2 * S x ^ 2 := by ring
          rw [h4]
          have hmul : μ x * S x ^ 2 ≥ 0 := mul_nonneg hμx (sq_nonneg _)
          nlinarith
    _ = S_max ^ 2 * ∑ x ∈ 𝔪, μ x * S x ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ S_max ^ 2 * ∑ x ∈ Ω, μ x * S x ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg S_max)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
            mul_nonneg (hμ x hx) (sq_nonneg _)

/-- **Smoothed Major-Arc Model `L^2` Difference-of-Squares Bound** (Pintz–Althöfer eq. (4.8)):
if `|F(x) - V(x)| ≤ Δ` everywhere on `(Ω, μ)`, then
`∑ μ(x) (F(x)^2 - V(x)^2)^2 ≤ 2 Δ^2 (∑ μ(x) F(x)^2 + ∑ μ(x) V(x)^2)`. -/
theorem major_arc_difference_of_squares_l2_bound {α : Type*}
    (Ω : Finset α) (μ F V : α → ℝ) {Δ : ℝ}
    (hμ : ∀ x ∈ Ω, 0 ≤ μ x) (_hΔ : 0 ≤ Δ) (hdiff : ∀ x ∈ Ω, |F x - V x| ≤ Δ) :
    ∑ x ∈ Ω, μ x * (F x ^ 2 - V x ^ 2) ^ 2 ≤
      2 * Δ ^ 2 * (∑ x ∈ Ω, μ x * F x ^ 2 + ∑ x ∈ Ω, μ x * V x ^ 2) := by
  have hpt : ∀ x ∈ Ω,
      μ x * (F x ^ 2 - V x ^ 2) ^ 2 ≤ 2 * Δ ^ 2 * (μ x * F x ^ 2 + μ x * V x ^ 2) := by
    intro x hx
    have hμx : 0 ≤ μ x := hμ x hx
    have hd_sq : (F x - V x) ^ 2 ≤ Δ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hdiff x hx) 2
      simpa [sq_abs] using this
    have hsum_sq : (F x + V x) ^ 2 ≤ 2 * (F x ^ 2 + V x ^ 2) := by
      have h0 : 0 ≤ (F x - V x) ^ 2 := sq_nonneg _
      linarith
    have hfac : (F x ^ 2 - V x ^ 2) ^ 2 = (F x - V x) ^ 2 * (F x + V x) ^ 2 := by ring
    rw [hfac]
    have hprod : (F x - V x) ^ 2 * (F x + V x) ^ 2 ≤ Δ ^ 2 * (2 * (F x ^ 2 + V x ^ 2)) :=
      mul_le_mul hd_sq hsum_sq (sq_nonneg _) (sq_nonneg Δ)
    have hmul := mul_le_mul_of_nonneg_left hprod hμx
    linarith
  calc
    ∑ x ∈ Ω, μ x * (F x ^ 2 - V x ^ 2) ^ 2
        ≤ ∑ x ∈ Ω, 2 * Δ ^ 2 * (μ x * F x ^ 2 + μ x * V x ^ 2) := Finset.sum_le_sum hpt
    _ = 2 * Δ ^ 2 * ∑ x ∈ Ω, (μ x * F x ^ 2 + μ x * V x ^ 2) := by rw [← Finset.mul_sum]
    _ = 2 * Δ ^ 2 * (∑ x ∈ Ω, μ x * F x ^ 2 + ∑ x ∈ Ω, μ x * V x ^ 2) := by
          rw [Finset.sum_add_distrib]

/-- **Dyadic Exceptional-Set Telescoping** (Pintz–Althöfer §§3 & 4.4): if `E(0) = 0` and each
dyadic block satisfies `E(j + 1) - E(j) ≤ C · r^(j + 1)` with `r > 1` (`r = 2^γ > 1`), then
`E(J) ≤ (r / (r - 1)) · C · r^J`. -/
theorem dyadic_exceptional_telescoping (E : ℕ → ℝ) {C r : ℝ}
    (hE0 : E 0 = 0) (hC : 0 ≤ C) (hr : 1 < r)
    (hstep : ∀ j : ℕ, E (j + 1) - E j ≤ C * r ^ (j + 1)) (J : ℕ) :
    E J ≤ r / (r - 1) * C * r ^ J := by
  have hr_sub : 0 < r - 1 := by linarith
  suffices h : (r - 1) * E J ≤ C * r * (r ^ J - 1) by
    have hle : (r - 1) * E J ≤ C * r * r ^ J := by
      have : 0 ≤ C * r := by positivity
      linarith
    rw [show r / (r - 1) * C * r ^ J = (C * r * r ^ J) / (r - 1) by ring]
    exact (le_div_iff₀ hr_sub).mpr (by linarith)
  induction J with
  | zero => simp [hE0]
  | succ k ih =>
      have hk := hstep k
      have hmul_step : (r - 1) * (E (k + 1) - E k) ≤ (r - 1) * (C * r ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hk (le_of_lt hr_sub)
      have halg : C * r * (r ^ k - 1) + (r - 1) * (C * r ^ (k + 1)) =
          C * r * (r ^ (k + 1) - 1) := by
        rw [pow_succ]
        ring
      linarith

/-- **Major-Arc Disjointness Square-Root Floor Barrier**: pairwise disjointness of the standard
major arcs `𝔐(P) = ⋃_{q ≤ P} {|α - a/q| ≤ P / (q X)}` requires `2 P^2 < X` (Pintz–Althöfer §4.3,
p. 7). Under `2 P^2 < X` (`P > 0`), the minor-arc rational-denominator term `X / P` in eq. (3.3)
strictly exceeds `√(2 X) = √2 · √X`, establishing the hard `X^{1/2}` square-root barrier for all
disjoint-arc `L^∞ × L^2` Bessel splits. -/
theorem disjoint_major_arcs_minor_spike_gt_sqrt_two_mul_sqrt
    {P X : ℝ} (hP : 0 < P) (hdisj : 2 * P ^ 2 < X) :
    Real.sqrt (2 * X) < X / P := by
  have hX : 0 < X := by nlinarith
  have h2X_nn : 0 ≤ 2 * X := by positivity
  have hXP_pos : 0 < X / P := div_pos hX hP
  have hsq_lt : (Real.sqrt (2 * X)) ^ 2 < (X / P) ^ 2 := by
    rw [Real.sq_sqrt h2X_nn, div_pow]
    have hP2 : 0 < P ^ 2 := sq_pos_of_pos hP
    rw [lt_div_iff₀ hP2]
    nlinarith
  nlinarith [Real.sqrt_nonneg (2 * X)]

/-- **Minor-Arc Parseval `L^∞` Floor**: on any positive-measure minor-arc set `𝔪` carrying
Parseval mass `M₂ = ∑_{x ∈ 𝔪} μ(x) S(x)^2`, every uniform minor-arc bound `|S(x)| ≤ S_max`
satisfies `M₂ / (∑_{x ∈ 𝔪} μ(x)) ≤ S_max^2`. -/
theorem minor_arc_parseval_sup_sq_lower_bound {α : Type*}
    (𝔪 : Finset α) (μ S : α → ℝ) {S_max : ℝ}
    (hμ : ∀ x ∈ 𝔪, 0 ≤ μ x) (hmeas_pos : 0 < ∑ x ∈ 𝔪, μ x)
    (hsup : ∀ x ∈ 𝔪, |S x| ≤ S_max) :
    (∑ x ∈ 𝔪, μ x * S x ^ 2) / (∑ x ∈ 𝔪, μ x) ≤ S_max ^ 2 := by
  rw [div_le_iff₀ hmeas_pos]
  calc
    ∑ x ∈ 𝔪, μ x * S x ^ 2
        ≤ ∑ x ∈ 𝔪, μ x * S_max ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hsq : S x ^ 2 ≤ S_max ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg (S x)) (hsup x hx) 2
            simpa [sq_abs] using this
          exact mul_le_mul_of_nonneg_left hsq (hμ x hx)
    _ = S_max ^ 2 * ∑ x ∈ 𝔪, μ x := by
          rw [← Finset.sum_mul, mul_comm]

end TruthMines.GoldbachExceptionalAndChenBarriers
