import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Algebra.Polynomial.Div

/-!
# Higher-Derivative Sendov Extremal Radii, Iterated Gauss–Lucas, and Peripheral-Zero Disks

This module establishes the foundational polynomial geometry for Blagovest Sendov's higher-order
critical-point problems (*Serdica Math. J.* **28** (2002), 283–304):

1. **Iterated formal derivative (`higherDeriv s p`)**: degree, leading coefficient, affine
   covariance `higherDeriv s (p.comp (C u * X + C c))`, linear-factor operator decomposition
   `higherDeriv s ((X - C a) * q) = (X - C a) * higherDeriv s q + C s * higherDeriv (s - 1) q`,
   auxiliary power identity `derivative ((X - C a)^s * g) = (X - C a)^(s-1) * G`, and complete
   linear factorization over `ℂ` indexed by `Fin p.natDegree`.
2. **Iterated Gauss–Lucas confinement**: if all zeros of `p : ℂ[X]` lie in `Metric.closedBall c R`
   and `s < p.natDegree`, then all zeros of `higherDeriv s p` lie in `Metric.closedBall c R`.
3. **Sendov's peripheral-zero disk theorem** (Sendov 2002, Lemma 5 & Theorem 4): if all zeros of
   `p` lie in the closed unit disk and `p(a) = 0` with `‖a‖ = 1` (`1 ≤ s < p.natDegree`), then
   `higherDeriv s p` has a zero inside the closed disk `D(a / (s + 1), s / (s + 1))` (giving
   distance `≤ 2s / (s + 1)` from `a`, and `≤ 1` for `s = 1`), proved purely from iterated
   Gauss–Lucas and logarithmic differentiation without external apolarity axioms.
4. **Equivalence of normalized and unnormalized extremal radii**: Sendov's minimal-enclosing-disk
   extremal radius `sendovNormalizedRadius n s` (over polynomials whose minimal enclosing zero disk
   is `D(0, 1)`, Sendov 2002 eq. (1) & Conjecture 5) coincides identically with the closed-unit-disk
   extremal radius `higherDerivSendovRadius n s` for all `1 ≤ s < n`, and satisfies
   `1 ≤ sendovNormalizedRadius n s = higherDerivSendovRadius n s ≤ 2`.
-/

set_option autoImplicit false

noncomputable section

namespace TruthMines.HigherDerivativeSendovAsymptotics

open scoped Polynomial
open Polynomial

/-! ## Iterated polynomial derivative -/

/-- The `s`-th formal derivative `p^{(s)}` of a complex polynomial `p : ℂ[X]`. -/
def higherDeriv (s : ℕ) (p : ℂ[X]) : ℂ[X] :=
  (Polynomial.derivative : ℂ[X] → ℂ[X])^[s] p

@[simp]
theorem higherDeriv_zero (p : ℂ[X]) : higherDeriv 0 p = p := rfl

@[simp]
theorem higherDeriv_one (p : ℂ[X]) : higherDeriv 1 p = derivative p := rfl

theorem higherDeriv_succ (s : ℕ) (p : ℂ[X]) :
    higherDeriv (s + 1) p = derivative (higherDeriv s p) :=
  Function.iterate_succ_apply' _ s p

theorem higherDeriv_succ' (s : ℕ) (p : ℂ[X]) :
    higherDeriv (s + 1) p = higherDeriv s (derivative p) :=
  Function.iterate_succ_apply _ s p

theorem higherDeriv_add (s : ℕ) (p q : ℂ[X]) :
    higherDeriv s (p + q) = higherDeriv s p + higherDeriv s q := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [higherDeriv_succ, ih, derivative_add, ← higherDeriv_succ, ← higherDeriv_succ]

theorem higherDeriv_C_mul (s : ℕ) (c : ℂ) (p : ℂ[X]) :
    higherDeriv s (C c * p) = C c * higherDeriv s p := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [higherDeriv_succ, ih, derivative_C_mul, ← higherDeriv_succ]

theorem higherDeriv_sub (s : ℕ) (p q : ℂ[X]) :
    higherDeriv s (p - q) = higherDeriv s p - higherDeriv s q := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [higherDeriv_succ, ih, derivative_sub, ← higherDeriv_succ, ← higherDeriv_succ]

@[simp]
theorem higherDeriv_C {s : ℕ} (hs : 1 ≤ s) (c : ℂ) : higherDeriv s (C c) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [higherDeriv_succ', derivative_C]
  clear hs
  induction k with
  | zero => rfl
  | succ k ih => rw [higherDeriv_succ, ih, derivative_zero]

/-- Over `ℂ`, differentiation drops `natDegree` by `1` whenever `1 ≤ p.natDegree`. -/
theorem natDegree_derivative_complex {p : ℂ[X]} (hp : 1 ≤ p.natDegree) :
    (derivative p).natDegree = p.natDegree - 1 := by
  apply le_antisymm (natDegree_derivative_le p)
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hp]
  have hlc : p.coeff p.natDegree ≠ 0 := by
    rw [← leadingCoeff, leadingCoeff_ne_zero]
    intro h0
    rw [h0, natDegree_zero] at hp
    omega
  have hdeg_ne : ((p.natDegree - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by omega : (p.natDegree - 1) + 1 ≠ 0)
  exact mul_ne_zero hlc hdeg_ne

/-- Over `ℂ`, `(derivative p).leadingCoeff = p.leadingCoeff * p.natDegree` when `1 ≤ p.natDegree`. -/
theorem leadingCoeff_derivative_complex {p : ℂ[X]} (hp : 1 ≤ p.natDegree) :
    (derivative p).leadingCoeff = p.leadingCoeff * (p.natDegree : ℂ) := by
  rw [leadingCoeff, natDegree_derivative_complex hp, coeff_derivative, Nat.sub_add_cancel hp,
    leadingCoeff]
  congr 1
  have hcast : ((p.natDegree - 1 : ℕ) : ℂ) + 1 = ((p.natDegree - 1 + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Nat.sub_add_cancel hp]

/-- If `p ≠ 0` and `s ≤ p.natDegree`, `higherDeriv s p` is nonzero of degree `p.natDegree - s`. -/
theorem natDegree_higherDeriv_and_ne_zero :
    ∀ (s : ℕ) {p : ℂ[X]}, p ≠ 0 → s ≤ p.natDegree →
      (higherDeriv s p).natDegree = p.natDegree - s ∧ higherDeriv s p ≠ 0
  | 0, p, hp, _ => ⟨Nat.sub_zero _, hp⟩
  | s + 1, p, hp, hs => by
      have hs' : s ≤ p.natDegree := Nat.le_of_succ_le hs
      obtain ⟨hdeg, hne⟩ := natDegree_higherDeriv_and_ne_zero s hp hs'
      have hpos : 1 ≤ (higherDeriv s p).natDegree := by omega
      have hdeg1 : (higherDeriv (s + 1) p).natDegree = p.natDegree - (s + 1) := by
        rw [higherDeriv_succ, natDegree_derivative_complex hpos, hdeg]
        omega
      have hlc : (higherDeriv (s + 1) p).leadingCoeff ≠ 0 := by
        rw [higherDeriv_succ, leadingCoeff_derivative_complex hpos]
        apply mul_ne_zero (leadingCoeff_ne_zero.mpr hne)
        exact_mod_cast (by omega : (higherDeriv s p).natDegree ≠ 0)
      exact ⟨hdeg1, leadingCoeff_ne_zero.mp hlc⟩

theorem natDegree_higherDeriv {s : ℕ} {p : ℂ[X]} (hp : p ≠ 0) (hs : s ≤ p.natDegree) :
    (higherDeriv s p).natDegree = p.natDegree - s :=
  (natDegree_higherDeriv_and_ne_zero s hp hs).1

theorem higherDeriv_ne_zero {s : ℕ} {p : ℂ[X]} (hp : p ≠ 0) (hs : s ≤ p.natDegree) :
    higherDeriv s p ≠ 0 :=
  (natDegree_higherDeriv_and_ne_zero s hp hs).2

/-- When `s < p.natDegree`, `higherDeriv s p` has at least one complex root. -/
theorem exists_root_higherDeriv {s : ℕ} {p : ℂ[X]} (hs : s < p.natDegree) :
    ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ := by
  have hp : p ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hs
    omega
  have hdeg : 0 < (higherDeriv s p).natDegree := by
    rw [natDegree_higherDeriv hp (Nat.le_of_lt hs)]
    omega
  exact Complex.exists_root (natDegree_pos_iff_degree_pos.mp hdeg)

/-- Affine covariance of iterated formal differentiation:
`(p(u X + c))^{(s)} = u^s p^{(s)}(u X + c)`. -/
theorem higherDeriv_comp_C_mul_X_add_C (s : ℕ) (u c : ℂ) (p : ℂ[X]) :
    higherDeriv s (p.comp (C u * X + C c)) =
      C (u ^ s) * (higherDeriv s p).comp (C u * X + C c) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [higherDeriv_succ, ih, derivative_C_mul, derivative_comp]
    have hlin : derivative (C u * X + C c) = C u := by
      rw [derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero]
    rw [hlin, higherDeriv_succ, ← mul_assoc, ← C_mul, pow_succ]

/-- Rotation/scaling covariance `(p(u X))^{(s)} = u^s p^{(s)}(u X)`. -/
theorem higherDeriv_comp_C_mul_X (s : ℕ) (u : ℂ) (p : ℂ[X]) :
    higherDeriv s (p.comp (C u * X)) = C (u ^ s) * (higherDeriv s p).comp (C u * X) := by
  simpa using higherDeriv_comp_C_mul_X_add_C s u 0 p

/-- Linear-factor operator decomposition:
`((X - C a) * q)^{(s)} = (X - C a) * q^{(s)} + s * q^{(s - 1)}` for `s ≥ 1`. -/
theorem higherDeriv_X_sub_C_mul {s : ℕ} (hs : 1 ≤ s) (a : ℂ) (q : ℂ[X]) :
    higherDeriv s ((X - C a) * q) =
      (X - C a) * higherDeriv s q + C (s : ℂ) * higherDeriv (s - 1) q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self, higherDeriv_one, higherDeriv_zero, Nat.cast_one]
    rw [derivative_mul, derivative_X_sub_C, one_mul, add_comm, C_1, one_mul]
  | succ k ih =>
    have hsub1 : 1 + (k + 1) - 1 = 1 + k := by omega
    have hsub0 : 1 + k - 1 = k := by omega
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
    rw [higherDeriv_succ, ih, hsub0, derivative_add, derivative_mul, derivative_X_sub_C,
      one_mul, derivative_C_mul]
    simp only [← higherDeriv_succ]
    rw [show (1 + k + 1 : ℕ) - 1 = 1 + k by omega]
    push_cast
    simp only [C_add, C_1]
    ring

/-- Auxiliary Gauss–Lucas factorization `((X - C a)^s * g)' = (X - C a)^(s - 1) * ((X - C a) g' + s g)`. -/
theorem derivative_X_sub_C_pow_mul {s : ℕ} (hs : 1 ≤ s) (a : ℂ) (g : ℂ[X]) :
    derivative ((X - C a) ^ s * g) =
      (X - C a) ^ (s - 1) * ((X - C a) * derivative g + C (s : ℂ) * g) := by
  rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
  have hpow : (X - C a) ^ s = (X - C a) ^ (s - 1) * (X - C a) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ]
  rw [hpow]
  ring

/-- Explicit iterated derivative of `X ^ n` for `s ≤ n`. -/
theorem higherDeriv_X_pow (n : ℕ) :
    ∀ {s : ℕ}, s ≤ n →
      higherDeriv s (X ^ n : ℂ[X]) =
        C (∏ k ∈ Finset.range s, ((n - k : ℕ) : ℂ)) * X ^ (n - s)
  | 0, _ => by simp
  | s + 1, hs => by
      have hs' : s ≤ n := Nat.le_of_succ_le hs
      rw [higherDeriv_succ, higherDeriv_X_pow n hs', derivative_C_mul, derivative_X_pow,
        Finset.prod_range_succ, C_mul]
      have hsub : n - s - 1 = n - (s + 1) := by omega
      rw [hsub]
      ring

/-! ## Complete linear factorization over `ℂ` and logarithmic derivative -/

/-- Every nonzero polynomial `p : ℂ[X]` of degree `r` splits as
`C p.leadingCoeff * ∏ j : Fin r, (X - C (ζ j))`. -/
theorem exists_fin_roots_of_natDegree :
    ∀ (r : ℕ) {p : ℂ[X]}, p ≠ 0 → p.natDegree = r →
      ∃ ζ : Fin r → ℂ, p = C p.leadingCoeff * ∏ j : Fin r, (X - C (ζ j))
  | 0, p, hp, hdeg => by
      refine ⟨Fin.elim0, ?_⟩
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hdeg]
      rw [leadingCoeff, hdeg]
  | r + 1, p, hp, hdeg => by
      have hpos : 0 < p.degree :=
        natDegree_pos_iff_degree_pos.mp (by omega)
      obtain ⟨a, ha⟩ := Complex.exists_root hpos
      obtain ⟨q, hq_eq⟩ := dvd_iff_isRoot.mpr ha
      have hxa_ne : (X - C a : ℂ[X]) ≠ 0 := X_sub_C_ne_zero a
      have hq_ne : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq_eq
        exact hp hq_eq
      have hq_deg : q.natDegree = r := by
        have := natDegree_mul hxa_ne hq_ne
        rw [← hq_eq, hdeg, natDegree_X_sub_C] at this
        omega
      have hlc : p.leadingCoeff = q.leadingCoeff := by
        rw [hq_eq, leadingCoeff_mul, (monic_X_sub_C a).leadingCoeff, one_mul]
      obtain ⟨ζ', hq_fac⟩ := exists_fin_roots_of_natDegree r hq_ne hq_deg
      refine ⟨Fin.cons a ζ', ?_⟩
      rw [hlc, Fin.prod_univ_succ, Fin.cons_zero]
      conv_lhs => rw [hq_eq, hq_fac]
      simp only [Fin.cons_succ]
      ring

/-- Every root of `C c * ∏ j : Fin r, (X - C (ζ j))` (`c ≠ 0`) is one of the `ζ j`, and vice versa. -/
theorem isRoot_C_mul_prod_X_sub_C_iff {r : ℕ} {c : ℂ} (hc : c ≠ 0) (ζ : Fin r → ℂ) (z : ℂ) :
    (C c * ∏ j : Fin r, (X - C (ζ j))).IsRoot z ↔ ∃ j : Fin r, z = ζ j := by
  simp only [IsRoot.def, eval_mul, eval_C, eval_prod, eval_sub, eval_X, mul_eq_zero, hc,
    false_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]

/-- Derivative of a finite product of linear factors over `Finset`. -/
theorem derivative_finset_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (ζ : ι → ℂ) :
    derivative (∏ j ∈ s, (X - C (ζ j))) =
      ∑ j ∈ s, ∏ k ∈ s.erase j, (X - C (ζ k)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, derivative_X_sub_C, one_mul, ih,
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    have ha_not : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert ha_not]

/-- Logarithmic derivative of a finite product of linear factors at a non-root `z`. -/
theorem eval_derivative_prod_div {r : ℕ} (ζ : Fin r → ℂ) (z : ℂ)
    (hz : ∀ j : Fin r, z ≠ ζ j) :
    eval z (derivative (∏ j : Fin r, (X - C (ζ j)))) /
        eval z (∏ j : Fin r, (X - C (ζ j))) =
      ∑ j : Fin r, (z - ζ j)⁻¹ := by
  rw [derivative_finset_prod_X_sub_C, eval_finsetSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_prod, eval_prod]
  have hsplit : (∏ k : Fin r, eval z (X - C (ζ k))) =
      (z - ζ j) * ∏ k ∈ Finset.univ.erase j, eval z (X - C (ζ k)) := by
    have h := Finset.mul_prod_erase (Finset.univ : Finset (Fin r))
      (fun k => eval z (X - C (ζ k))) (Finset.mem_univ j)
    simpa [eval_sub, eval_X, eval_C] using h.symm
  have hprod_ne : (∏ k ∈ Finset.univ.erase j, eval z (X - C (ζ k))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact hz k
  rw [hsplit, div_mul_eq_div_div_swap, div_self hprod_ne, one_div]

/-! ## Iterated Gauss–Lucas closed-ball confinement -/

/-- By Gauss–Lucas, if `1 < p.natDegree` and all roots of `p` lie in `Metric.closedBall c R`,
then all roots of `derivative p` lie in `Metric.closedBall c R`. -/
theorem roots_derivative_mem_closedBall {p : ℂ[X]} {c : ℂ} {R : ℝ}
    (hdeg : 1 < p.natDegree)
    (hroots : ∀ z : ℂ, p.IsRoot z → z ∈ Metric.closedBall c R)
    {ζ : ℂ} (hζ : (derivative p).IsRoot ζ) :
    ζ ∈ Metric.closedBall c R := by
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hp'_ne : derivative p ≠ 0 :=
    higherDeriv_ne_zero hp_ne (by omega : 1 ≤ p.natDegree)
  have hdeg_pos : 0 < p.degree :=
    natDegree_pos_iff_degree_pos.mp (by omega)
  have hmem_p' : ζ ∈ (derivative p).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨hp'_ne, by simpa [IsRoot.def] using hζ⟩
  have hconv : (derivative p).rootSet ℂ ⊆ convexHull ℝ (p.rootSet ℂ) :=
    Polynomial.rootSet_derivative_subset_convexHull_rootSet hdeg_pos
  have hsub : p.rootSet ℂ ⊆ Metric.closedBall c R := by
    intro z hz
    rw [mem_rootSet] at hz
    exact hroots z (by simpa [IsRoot.def] using hz.2)
  exact convexHull_min hsub (convex_closedBall c R) (hconv hmem_p')

/-- Iterated Gauss–Lucas confinement: for every `s < p.natDegree`, if all roots of `p` lie in
`Metric.closedBall c R`, then all roots of `higherDeriv s p` lie in `Metric.closedBall c R`. -/
theorem roots_higherDeriv_mem_closedBall :
    ∀ {s : ℕ} {p : ℂ[X]} {c : ℂ} {R : ℝ},
      s < p.natDegree →
      (∀ z : ℂ, p.IsRoot z → z ∈ Metric.closedBall c R) →
      ∀ {ζ : ℂ}, (higherDeriv s p).IsRoot ζ → ζ ∈ Metric.closedBall c R
  | 0, _, _, _, _, hroots, _, hζ => hroots _ hζ
  | s + 1, p, c, R, hs, hroots, ζ, hζ => by
      have hp_ne : p ≠ 0 := by
        intro h0
        rw [h0, natDegree_zero] at hs
        omega
      have hs' : s < p.natDegree := Nat.lt_of_succ_lt hs
      have hdeg_s : 1 < (higherDeriv s p).natDegree := by
        rw [natDegree_higherDeriv hp_ne (Nat.le_of_lt hs')]
        omega
      rw [higherDeriv_succ] at hζ
      exact roots_derivative_mem_closedBall hdeg_s
        (fun z hz => roots_higherDeriv_mem_closedBall hs' hroots hz) hζ

/-- Specialization of iterated Gauss–Lucas to the closed unit disk `‖z‖ ≤ 1`. -/
theorem roots_higherDeriv_norm_le_one {s : ℕ} {p : ℂ[X]}
    (hs : s < p.natDegree)
    (hroots : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1)
    {ζ : ℂ} (hζ : (higherDeriv s p).IsRoot ζ) :
    ‖ζ‖ ≤ 1 := by
  have hball : ∀ z : ℂ, p.IsRoot z → z ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hroots z hz
  simpa [Metric.mem_closedBall, dist_zero_right] using
    roots_higherDeriv_mem_closedBall hs hball hζ

/-! ## Sendov's peripheral-zero disk theorem -/

private lemma half_le_inv_one_sub_re {η : ℂ} (hη : ‖η‖ ≤ 1) (hne : 1 - η ≠ 0) :
    (1 : ℝ) / 2 ≤ ((1 - η)⁻¹).re := by
  have hsq : η.re * η.re + η.im * η.im ≤ 1 := by
    have h1 : Complex.normSq η ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg η]
    simpa [Complex.normSq_apply] using h1
  have hpos : 0 < Complex.normSq (1 - η) := Complex.normSq_pos.mpr hne
  rw [Complex.inv_re, le_div_iff₀ hpos]
  have hns : Complex.normSq (1 - η) = (1 - η.re) * (1 - η.re) + η.im * η.im := by
    simp [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re]
  nlinarith

private lemma dist_center_le_of_inv_one_sub_re {ζ : ℂ} {s : ℕ} (hs : 1 ≤ s)
    (hne : 1 - ζ ≠ 0)
    (hre : ((s : ℝ) + 1) / (2 * (s : ℝ)) ≤ ((1 - ζ)⁻¹).re) :
    ‖ζ - (1 : ℂ) / ((s : ℂ) + 1)‖ ≤ (s : ℝ) / ((s : ℝ) + 1) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have hpos : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr hne
  rw [Complex.inv_re, le_div_iff₀ hpos, div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * s)] at hre
  have hns : Complex.normSq (1 - ζ) = (1 - ζ.re) * (1 - ζ.re) + ζ.im * ζ.im := by
    simp [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re] at hre
  have hcenter_re : ((1 : ℂ) / ((s : ℂ) + 1)).re = 1 / ((s : ℝ) + 1) := by
    have hc : ((1 : ℂ) / ((s : ℂ) + 1)) = (((1 : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc, Complex.ofReal_re]
  have hcenter_im : ((1 : ℂ) / ((s : ℂ) + 1)).im = 0 := by
    have hc : ((1 : ℂ) / ((s : ℂ) + 1)) = (((1 : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hc, Complex.ofReal_im]
  have hsq_diff :
      ‖ζ - (1 : ℂ) / ((s : ℂ) + 1)‖ ^ 2 ≤ ((s : ℝ) / ((s : ℝ) + 1)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hcenter_re, hcenter_im, sub_zero]
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hs1_pos)]
    have hring :
        ((ζ.re - 1 / ((s : ℝ) + 1)) * (ζ.re - 1 / ((s : ℝ) + 1)) + ζ.im * ζ.im) *
            ((s : ℝ) + 1) ^ 2 - (s : ℝ) ^ 2 =
          ((s : ℝ) + 1) *
            (((s : ℝ) + 1) * ((1 - ζ.re) * (1 - ζ.re) + ζ.im * ζ.im) -
              (1 - ζ.re) * (2 * (s : ℝ))) := by
      field_simp [hs1_pos.ne']
      ring
    nlinarith [hre, hns, hring]
  have hrhs_nn : 0 ≤ (s : ℝ) / ((s : ℝ) + 1) := div_nonneg hs_pos.le hs1_pos.le
  nlinarith [norm_nonneg (ζ - (1 : ℂ) / ((s : ℂ) + 1)), hsq_diff]

/-- **Sendov's Peripheral-Zero Disk Theorem** (Bl. Sendov, *Serdica Math. J.* **28** (2002),
Lemma 5, p. 291): if all zeros of `p : ℂ[X]` lie in the closed unit disk and `p(a) = 0` with
`‖a‖ = 1` (`1 ≤ s < p.natDegree`), then `higherDeriv s p` has at least one zero inside the closed
disk centered at `a / (s + 1)` of radius `s / (s + 1)`. -/
theorem sendov_peripheral_zero_disk {p : ℂ[X]} {s : ℕ} {a : ℂ}
    (hs1 : 1 ≤ s) (hsn : s < p.natDegree)
    (hroots : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1)
    (ha_root : p.IsRoot a) (ha_norm : ‖a‖ = 1) :
    ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ ∧
      ‖ζ - a / ((s : ℂ) + 1)‖ ≤ (s : ℝ) / ((s : ℝ) + 1) := by
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ha_norm
    norm_num at ha_norm
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hsn
    omega
  -- Rotate to a = 1 via p₁(X) = p(a X)
  let p₁ : ℂ[X] := p.comp (C a * X)
  have hp₁_deg : p₁.natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_C_mul ha_ne, natDegree_X, mul_one]
  have hp₁_ne : p₁ ≠ 0 := by
    intro h0
    have : p₁.natDegree = 0 := by rw [h0, natDegree_zero]
    omega
  have hp₁_roots : ∀ z : ℂ, p₁.IsRoot z → ‖z‖ ≤ 1 := by
    intro z hz
    have hroot : p.IsRoot (a * z) := by
      simpa [p₁, IsRoot.def, eval_comp, eval_mul, eval_C, eval_X] using hz
    have hnorm := hroots (a * z) hroot
    rwa [norm_mul, ha_norm, one_mul] at hnorm
  have hp₁_one : p₁.IsRoot 1 := by
    simpa [p₁, IsRoot.def, eval_comp, eval_mul, eval_C, eval_X] using ha_root
  -- Factor p₁ = (X - 1) * q and let g = higherDeriv (s - 1) q
  obtain ⟨q, hq_eq⟩ := dvd_iff_isRoot.mpr hp₁_one
  have hx1_ne : (X - C (1 : ℂ) : ℂ[X]) ≠ 0 := X_sub_C_ne_zero 1
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq_eq
    exact hp₁_ne hq_eq
  have hq_deg : q.natDegree = p.natDegree - 1 := by
    have := natDegree_mul hx1_ne hq_ne
    rw [← hq_eq, hp₁_deg, natDegree_X_sub_C] at this
    omega
  have hq_roots : ∀ z : ℂ, q.IsRoot z → ‖z‖ ≤ 1 := by
    intro z hz
    apply hp₁_roots z
    rw [IsRoot.def, hq_eq, eval_mul, hz.eq_zero, mul_zero]
  let g : ℂ[X] := higherDeriv (s - 1) q
  have hsm1_lt : s - 1 < q.natDegree := by omega
  let r : ℕ := p.natDegree - s
  have hr_pos : 1 ≤ r := by omega
  have hg_ne : g ≠ 0 := higherDeriv_ne_zero hq_ne (Nat.le_of_lt hsm1_lt)
  have hg_deg : g.natDegree = r := by
    dsimp [g, r]
    rw [natDegree_higherDeriv hq_ne (Nat.le_of_lt hsm1_lt), hq_deg]
    omega
  have hg_roots : ∀ η : ℂ, g.IsRoot η → ‖η‖ ≤ 1 :=
    fun _ hη => roots_higherDeriv_norm_le_one hsm1_lt hq_roots hη
  have hG_eq : higherDeriv s p₁ = (X - C 1) * derivative g + C (s : ℂ) * g := by
    rw [hq_eq, higherDeriv_X_sub_C_mul hs1]
    have hsub : higherDeriv s q = derivative g := by
      dsimp [g]
      conv_lhs => rw [← Nat.sub_add_cancel hs1, higherDeriv_succ]
    rw [hsub]
  -- Helper to rotate a root ζ₁ of higherDeriv s p₁ back to ζ = a * ζ₁ of higherDeriv s p
  suffices h1 : ∃ ζ₁ : ℂ, (higherDeriv s p₁).IsRoot ζ₁ ∧
      ‖ζ₁ - (1 : ℂ) / ((s : ℂ) + 1)‖ ≤ (s : ℝ) / ((s : ℝ) + 1) by
    obtain ⟨ζ₁, hζ₁_root, hζ₁_dist⟩ := h1
    refine ⟨a * ζ₁, ?_, ?_⟩
    · have hcomp := higherDeriv_comp_C_mul_X s a p
      have heval : eval ζ₁ (higherDeriv s p₁) = 0 := hζ₁_root
      rw [show p₁ = p.comp (C a * X) from rfl, hcomp, eval_mul, eval_C, eval_comp,
        eval_mul, eval_C, eval_X] at heval
      rcases mul_eq_zero.mp heval with ha_pow | hroot
      · exact False.elim (pow_ne_zero s ha_ne ha_pow)
      · exact hroot
    · have hmul : a * ζ₁ - a / ((s : ℂ) + 1) = a * (ζ₁ - (1 : ℂ) / ((s : ℂ) + 1)) := by ring
      rw [hmul, norm_mul, ha_norm, one_mul]
      exact hζ₁_dist
  -- Now prove the a = 1 statement depending on whether g(1) = 0
  by_cases hg1 : eval 1 g = 0
  · refine ⟨1, ?_, ?_⟩
    · simp [IsRoot.def, hG_eq, hg1]
    · have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      have hdiff : (1 : ℂ) - (1 : ℂ) / ((s : ℂ) + 1) = (((s : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) := by
        have hs1c : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast hs1_pos.ne'
        push_cast
        field_simp [hs1c]
        ring
      rw [hdiff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · -- g(1) ≠ 0: compare logarithmic derivatives of G = higherDeriv s p₁ and g at z = 1
    let G : ℂ[X] := higherDeriv s p₁
    have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hG1 : eval 1 G = (s : ℂ) * eval 1 g := by
      simp [G, hG_eq]
    have hG1_ne : eval 1 G ≠ 0 := by
      rw [hG1]
      exact mul_ne_zero hs_ne hg1
    have hG'_eq : derivative G =
        (X - C 1) * derivative (derivative g) + C ((s : ℂ) + 1) * derivative g := by
      dsimp [G]
      rw [hG_eq, derivative_add, derivative_mul, derivative_X_sub_C, one_mul, derivative_C_mul,
        C_add, C_1]
      ring
    have hG'1 : eval 1 (derivative G) = ((s : ℂ) + 1) * eval 1 (derivative g) := by
      simp [hG'_eq]
    have hG_ne : G ≠ 0 := higherDeriv_ne_zero hp₁_ne (by omega)
    have hG_deg : G.natDegree = r := by
      dsimp [G, r]
      rw [natDegree_higherDeriv hp₁_ne (by omega), hp₁_deg]
    obtain ⟨η, hg_fac⟩ := exists_fin_roots_of_natDegree r hg_ne hg_deg
    obtain ⟨ζ, hG_fac⟩ := exists_fin_roots_of_natDegree r hG_ne hG_deg
    have hg_lc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne
    have hG_lc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG_ne
    have hη_ne1 : ∀ k : Fin r, (1 : ℂ) ≠ η k := by
      intro k hk
      apply hg1
      have : g.IsRoot 1 := by
        rw [hg_fac, isRoot_C_mul_prod_X_sub_C_iff hg_lc]
        exact ⟨k, hk⟩
      exact this
    have hζ_ne1 : ∀ j : Fin r, (1 : ℂ) ≠ ζ j := by
      intro j hj
      apply hG1_ne
      have : G.IsRoot 1 := by
        rw [hG_fac, isRoot_C_mul_prod_X_sub_C_iff hG_lc]
        exact ⟨j, hj⟩
      exact this
    have hlog_g : eval 1 (derivative g) / eval 1 g = ∑ k : Fin r, (1 - η k)⁻¹ := by
      conv_lhs => rw [hg_fac]
      rw [derivative_C_mul, eval_mul, eval_mul, eval_C,
        mul_div_mul_left _ _ hg_lc, eval_derivative_prod_div η 1 hη_ne1]
    have hlog_G : eval 1 (derivative G) / eval 1 G = ∑ j : Fin r, (1 - ζ j)⁻¹ := by
      conv_lhs => rw [hG_fac]
      rw [derivative_C_mul, eval_mul, eval_mul, eval_C,
        mul_div_mul_left _ _ hG_lc, eval_derivative_prod_div ζ 1 hζ_ne1]
    have hrel :
        ∑ j : Fin r, (1 - ζ j)⁻¹ =
          (((s : ℂ) + 1) / (s : ℂ)) * ∑ k : Fin r, (1 - η k)⁻¹ := by
      rw [← hlog_G, ← hlog_g, hG'1, hG1]
      field_simp [hs_ne, hg1]
    have hre_rel :
        ∑ j : Fin r, ((1 - ζ j)⁻¹).re =
          (((s : ℝ) + 1) / (s : ℝ)) * ∑ k : Fin r, ((1 - η k)⁻¹).re := by
      have hcast : (((s : ℂ) + 1) / (s : ℂ)) = ((((s : ℝ) + 1) / (s : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      have h := congrArg Complex.re hrel
      rw [hcast, Complex.re_ofReal_mul] at h
      simpa [Complex.re_sum] using h
    have hη_lb : ((r : ℝ) / 2) ≤ ∑ k : Fin r, ((1 - η k)⁻¹).re := by
      have hsum : ∑ _k : Fin r, ((1 : ℝ) / 2) ≤ ∑ k : Fin r, ((1 - η k)⁻¹).re := by
        apply Finset.sum_le_sum
        intro k _
        have hηk_root : g.IsRoot (η k) := by
          rw [hg_fac, isRoot_C_mul_prod_X_sub_C_iff hg_lc]
          exact ⟨k, rfl⟩
        exact half_le_inv_one_sub_re (hg_roots (η k) hηk_root) (sub_ne_zero.mpr (hη_ne1 k))
      simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_eq_mul_inv] using hsum
    have hζ_lb :
        (r : ℝ) * (((s : ℝ) + 1) / (2 * (s : ℝ))) ≤ ∑ j : Fin r, ((1 - ζ j)⁻¹).re := by
      rw [hre_rel]
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul := mul_le_mul_of_nonneg_left hη_lb (by positivity : 0 ≤ ((s : ℝ) + 1) / (s : ℝ))
      linarith [show (((s : ℝ) + 1) / (s : ℝ)) * ((r : ℝ) / 2) =
        (r : ℝ) * (((s : ℝ) + 1) / (2 * (s : ℝ))) by ring]
    -- Pigeonhole over Fin r (nonempty since 1 ≤ r)
    have hne_univ : (Finset.univ : Finset (Fin r)).Nonempty := by
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    by_contra h_none
    push Not at h_none
    have hstrict :
        ∑ j : Fin r, ((1 - ζ j)⁻¹).re <
          ∑ _j : Fin r, (((s : ℝ) + 1) / (2 * (s : ℝ))) := by
      apply Finset.sum_lt_sum_of_nonempty hne_univ
      intro j _
      have hroot_j : G.IsRoot (ζ j) := by
        rw [hG_fac, isRoot_C_mul_prod_X_sub_C_iff hG_lc]
        exact ⟨j, rfl⟩
      by_contra hge
      push Not at hge
      have hdist := dist_center_le_of_inv_one_sub_re hs1 (sub_ne_zero.mpr (hζ_ne1 j)) hge
      exact not_le_of_gt (h_none (ζ j) hroot_j) hdist
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hstrict
    linarith

/-- Corollary of `sendov_peripheral_zero_disk` (Sendov 2002, Theorem 4): any peripheral zero
`‖a‖ = 1` of a unit-disk polynomial has an `s`-th derivative zero within distance `2s / (s + 1)`. -/
theorem sendov_peripheral_zero_dist_le {p : ℂ[X]} {s : ℕ} {a : ℂ}
    (hs1 : 1 ≤ s) (hsn : s < p.natDegree)
    (hroots : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1)
    (ha_root : p.IsRoot a) (ha_norm : ‖a‖ = 1) :
    ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ ∧
      ‖a - ζ‖ ≤ (2 * (s : ℝ)) / ((s : ℝ) + 1) := by
  obtain ⟨ζ, hζ, hdist⟩ := sendov_peripheral_zero_disk hs1 hsn hroots ha_root ha_norm
  refine ⟨ζ, hζ, ?_⟩
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hs1c : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast hs1_pos.ne'
  have hsplit : a - ζ = (a - a / ((s : ℂ) + 1)) - (ζ - a / ((s : ℂ) + 1)) := by ring
  have hcenter : a - a / ((s : ℂ) + 1) = a * (((s : ℝ) / ((s : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    field_simp [hs1c]
    ring
  calc
    ‖a - ζ‖ = ‖(a - a / ((s : ℂ) + 1)) - (ζ - a / ((s : ℂ) + 1))‖ := by rw [hsplit]
    _ ≤ ‖a - a / ((s : ℂ) + 1)‖ + ‖ζ - a / ((s : ℂ) + 1)‖ := norm_sub_le _ _
    _ ≤ (s : ℝ) / ((s : ℝ) + 1) + (s : ℝ) / ((s : ℝ) + 1) := by
        rw [hcenter, norm_mul, ha_norm, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
    _ = (2 * (s : ℝ)) / ((s : ℝ) + 1) := by ring

/-! ## Extremal radii and equivalence of minimal-disk normalization -/

/-- `IsUnitDiskPoly n p` holds when `p : ℂ[X]` is nonzero of degree `n` with all complex zeros in
the closed unit disk `‖z‖ ≤ 1`. -/
def IsUnitDiskPoly (n : ℕ) (p : ℂ[X]) : Prop :=
  p ≠ 0 ∧ p.natDegree = n ∧ ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1

/-- `IsSendovMinimalDiskPoly n p` holds when `p` is a degree-`n` unit-disk polynomial for which
the closed unit disk `D(0, 1)` is the minimal-radius closed disk containing all zeros of `p`
(Sendov 2002, p. 286). -/
def IsSendovMinimalDiskPoly (n : ℕ) (p : ℂ[X]) : Prop :=
  IsUnitDiskPoly n p ∧
    ∀ (c : ℂ) (r : ℝ), r < 1 → ¬ (∀ z : ℂ, p.IsRoot z → ‖z - c‖ ≤ r)

/-- Minimum distance `min_{p^{(s)}(ζ) = 0} ‖a - ζ‖` from `a` to the zero set of `higherDeriv s p`. -/
def minHigherDerivDist (s : ℕ) (p : ℂ[X]) (a : ℂ) : ℝ :=
  sInf {d : ℝ | ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ ∧ d = ‖a - ζ‖}

theorem minHigherDerivDist_le_of_isRoot {s : ℕ} {p : ℂ[X]} {a ζ : ℂ}
    (hζ : (higherDeriv s p).IsRoot ζ) :
    minHigherDerivDist s p a ≤ ‖a - ζ‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact norm_nonneg _
  · exact ⟨ζ, hζ, rfl⟩

/-- When `s < p.natDegree`, `minHigherDerivDist s p a` is attained at an actual zero of `p^{(s)}`. -/
theorem exists_isRoot_dist_eq_minHigherDerivDist {s : ℕ} {p : ℂ[X]} (a : ℂ)
    (hs : s < p.natDegree) :
    ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ ∧ ‖a - ζ‖ = minHigherDerivDist s p a := by
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hs
    omega
  let G : ℂ[X] := higherDeriv s p
  let r : ℕ := p.natDegree - s
  have hr_pos : 1 ≤ r := by omega
  have hG_ne : G ≠ 0 := higherDeriv_ne_zero hp_ne (Nat.le_of_lt hs)
  have hG_deg : G.natDegree = r := natDegree_higherDeriv hp_ne (Nat.le_of_lt hs)
  obtain ⟨ζ, hG_fac⟩ := exists_fin_roots_of_natDegree r hG_ne hG_deg
  have hG_lc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG_ne
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ (fun j => ‖a - ζ j‖) hne
  have hj₀_root : G.IsRoot (ζ j₀) := by
    rw [hG_fac, isRoot_C_mul_prod_X_sub_C_iff hG_lc]
    exact ⟨j₀, rfl⟩
  refine ⟨ζ j₀, hj₀_root, ?_⟩
  apply le_antisymm
  · have hset_ne : ({d : ℝ | ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ ∧ d = ‖a - ζ‖}).Nonempty :=
      ⟨‖a - ζ j₀‖, ζ j₀, hj₀_root, rfl⟩
    apply le_csInf hset_ne
    rintro _ ⟨w, hw, rfl⟩
    change G.IsRoot w at hw
    rw [hG_fac, isRoot_C_mul_prod_X_sub_C_iff hG_lc] at hw
    obtain ⟨j, rfl⟩ := hw
    exact hj₀_min j (Finset.mem_univ j)
  · exact minHigherDerivDist_le_of_isRoot hj₀_root

theorem minHigherDerivDist_nonneg (s : ℕ) (p : ℂ[X]) (a : ℂ) :
    0 ≤ minHigherDerivDist s p a := by
  unfold minHigherDerivDist
  by_cases hne : ({d : ℝ | ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ ∧ d = ‖a - ζ‖}).Nonempty
  · apply le_csInf hne
    rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem minHigherDerivDist_le_two {n s : ℕ} {p : ℂ[X]} {a : ℂ}
    (hp : IsUnitDiskPoly n p) (hs : s < n) (ha : p.IsRoot a) :
    minHigherDerivDist s p a ≤ 2 := by
  have hs' : s < p.natDegree := by simpa [hp.2.1] using hs
  obtain ⟨ζ, hζ⟩ := exists_root_higherDeriv hs'
  have hζ_le : ‖ζ‖ ≤ 1 := roots_higherDeriv_norm_le_one hs' hp.2.2 hζ
  have ha_le : ‖a‖ ≤ 1 := hp.2.2 a ha
  calc
    minHigherDerivDist s p a ≤ ‖a - ζ‖ := minHigherDerivDist_le_of_isRoot hζ
    _ ≤ ‖a‖ + ‖ζ‖ := norm_sub_le a ζ
    _ ≤ 1 + 1 := add_le_add ha_le hζ_le
    _ = 2 := by norm_num

/-- Extremal higher-derivative Sendov radius over all degree-`n` polynomials with zeros in the
closed unit disk `D(0, 1)`. -/
def higherDerivSendovRadius (n s : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ (p : ℂ[X]) (a : ℂ),
    IsUnitDiskPoly n p ∧ p.IsRoot a ∧ d = minHigherDerivDist s p a}

/-- Sendov's normalized extremal radius `ρ_{n, s}` (Sendov 2002, p. 287 eq. (1) & Conjecture 5)
over degree-`n` polynomials whose minimal enclosing zero disk is `D(0, 1)`. -/
def sendovNormalizedRadius (n s : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ (p : ℂ[X]) (a : ℂ),
    IsSendovMinimalDiskPoly n p ∧ p.IsRoot a ∧ d = minHigherDerivDist s p a}

/-- For `n ≥ 2`, `X^n - 1` has `D(0, 1)` as its minimal enclosing zero disk, and its `s`-th
derivative (`1 ≤ s < n`) vanishes exclusively at `0`, witnessing `1 ≤ sendovNormalizedRadius n s`. -/
theorem isSendovMinimalDiskPoly_X_pow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    IsSendovMinimalDiskPoly n (X ^ n - 1 : ℂ[X]) := by
  have hdeg : (X ^ n - 1 : ℂ[X]).natDegree = n := by
    rw [show (1 : ℂ[X]) = C 1 from C_1.symm, natDegree_sub_C, natDegree_X_pow]
  have hne : (X ^ n - 1 : ℂ[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hunit : IsUnitDiskPoly n (X ^ n - 1 : ℂ[X]) := by
    refine ⟨hne, hdeg, ?_⟩
    intro z hz
    have hzn : z ^ n = 1 := by
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at hz
      exact hz
    have hnorm_pow : ‖z‖ ^ n = 1 := by rw [← norm_pow, hzn, norm_one]
    by_contra hgt
    push Not at hgt
    have : 1 < ‖z‖ ^ n := one_lt_pow₀ hgt (by omega : n ≠ 0)
    linarith
  refine ⟨hunit, ?_⟩
  intro c r hr hball
  -- Sum over the n distinct n-th roots of unity exp(2πi k / n)
  let ω : ℕ → ℂ := fun k => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))
  have hω_root : ∀ k : ℕ, (X ^ n - 1 : ℂ[X]).IsRoot (ω k) := by
    intro k
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn_ne]
    rw [harg]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  have hω_norm : ∀ k : ℕ, ‖ω k‖ = 1 := by
    intro k
    dsimp [ω]
    have hexp : 2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ) =
        (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg _) (hball (ω 0) (hω_root 0))
  have hω1_ne : ω 1 ≠ 1 := by
    intro h1
    dsimp [ω] at h1
    rw [Nat.cast_one, mul_one, Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
      · exact Complex.I_ne_zero
    have hm_eq : (1 : ℂ) / (n : ℂ) = (m : ℂ) := by
      apply mul_right_cancel₀ h2pi_ne
      calc
        (1 : ℂ) / (n : ℂ) * (2 * Real.pi * Complex.I) =
            2 * Real.pi * Complex.I / (n : ℂ) := by ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    have hmn : (1 : ℂ) = (m : ℂ) * (n : ℂ) := (div_eq_iff hn_ne).mp hm_eq
    have hmn_int : (1 : ℤ) = m * (n : ℤ) := by exact_mod_cast hmn
    have hdvd : (n : ℤ) ∣ 1 := ⟨m, by linarith⟩
    have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
    omega
  have hsum_zero : ∑ k ∈ Finset.range n, ω k = 0 := by
    have hω_pow : ∀ k : ℕ, ω k = (ω 1) ^ k := by
      intro k
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc
      ∑ k ∈ Finset.range n, ω k = ∑ k ∈ Finset.range n, (ω 1) ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        exact hω_pow k
      _ = ((ω 1) ^ n - 1) / (ω 1 - 1) := geom_sum_eq hω1_ne n
      _ = 0 := by
        have h1 : (ω 1) ^ n - 1 = 0 := by
          simpa [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one] using hω_root 1
        rw [h1, zero_div]
  have hsum_sq :
      ∑ k ∈ Finset.range n, ‖ω k - c‖ ^ 2 = (n : ℝ) * (1 + ‖c‖ ^ 2) := by
    have hpt : ∀ k : ℕ, ‖ω k - c‖ ^ 2 = 1 + ‖c‖ ^ 2 - 2 * (c.re * (ω k).re + c.im * (ω k).im) := by
      intro k
      have h1 : ‖ω k‖ ^ 2 = 1 := by rw [hω_norm k, one_pow]
      rw [← Complex.normSq_eq_norm_sq] at h1 ⊢
      rw [ ← Complex.normSq_eq_norm_sq c]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h1 ⊢
      linarith
    calc
      ∑ k ∈ Finset.range n, ‖ω k - c‖ ^ 2 =
          ∑ k ∈ Finset.range n, (1 + ‖c‖ ^ 2 - 2 * (c.re * (ω k).re + c.im * (ω k).im)) := by
        apply Finset.sum_congr rfl (fun k _ => hpt k)
      _ = (n : ℝ) * (1 + ‖c‖ ^ 2) -
          2 * (c.re * (∑ k ∈ Finset.range n, (ω k).re) +
            c.im * (∑ k ∈ Finset.range n, (ω k).im)) := by
        simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        ring
      _ = (n : ℝ) * (1 + ‖c‖ ^ 2) := by
        have hre0 : ∑ k ∈ Finset.range n, (ω k).re = 0 := by
          rw [← Complex.re_sum, hsum_zero, Complex.zero_re]
        have him0 : ∑ k ∈ Finset.range n, (ω k).im = 0 := by
          rw [← Complex.im_sum, hsum_zero, Complex.zero_im]
        rw [hre0, him0]
        ring
  have hsum_ub : ∑ k ∈ Finset.range n, ‖ω k - c‖ ^ 2 ≤ (n : ℝ) * r ^ 2 := by
    have hle : ∑ k ∈ Finset.range n, ‖ω k - c‖ ^ 2 ≤ ∑ _k ∈ Finset.range n, r ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      have hk := hball (ω k) (hω_root k)
      nlinarith [norm_nonneg (ω k - c)]
    simpa [Finset.sum_const, nsmul_eq_mul] using hle
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc2_nn : 0 ≤ ‖c‖ ^ 2 := sq_nonneg _
  nlinarith

theorem minHigherDerivDist_X_pow_sub_one {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) :
    minHigherDerivDist s (X ^ n - 1 : ℂ[X]) 1 = 1 := by
  have hderiv :
      higherDeriv s (X ^ n - 1 : ℂ[X]) =
        C (∏ k ∈ Finset.range s, ((n - k : ℕ) : ℂ)) * X ^ (n - s) := by
    rw [show (1 : ℂ[X]) = C 1 from C_1.symm, higherDeriv_sub,
      higherDeriv_X_pow n (Nat.le_of_lt hsn), higherDeriv_C hs1, sub_zero]
  have hprod_ne : (∏ k ∈ Finset.range s, ((n - k : ℕ) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    exact_mod_cast (by omega : n - k ≠ 0)
  have hroot_iff : ∀ ζ : ℂ, (higherDeriv s (X ^ n - 1 : ℂ[X])).IsRoot ζ ↔ ζ = 0 := by
    intro ζ
    rw [hderiv, IsRoot.def, eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero,
      or_iff_right hprod_ne, pow_eq_zero_iff (by omega : n - s ≠ 0)]
  have hset :
      {d : ℝ | ∃ ζ : ℂ, (higherDeriv s (X ^ n - 1 : ℂ[X])).IsRoot ζ ∧ d = ‖(1 : ℂ) - ζ‖} =
        {1} := by
    ext d
    simp only [Set.mem_singleton_iff]
    change (∃ ζ : ℂ, (higherDeriv s (X ^ n - 1 : ℂ[X])).IsRoot ζ ∧ d = ‖(1 : ℂ) - ζ‖) ↔ d = 1
    simp only [hroot_iff]
    constructor
    · rintro ⟨ζ, rfl, rfl⟩
      simp
    · rintro rfl
      exact ⟨0, rfl, by simp⟩
  unfold minHigherDerivDist
  rw [hset, csInf_singleton]

theorem bddAbove_higherDerivSendovSet (n s : ℕ) (hsn : s < n) :
    BddAbove {d : ℝ | ∃ (p : ℂ[X]) (a : ℂ),
      IsUnitDiskPoly n p ∧ p.IsRoot a ∧ d = minHigherDerivDist s p a} := by
  refine ⟨2, ?_⟩
  rintro _ ⟨p, a, hp, ha, rfl⟩
  exact minHigherDerivDist_le_two hp hsn ha

theorem bddAbove_sendovNormalizedSet (n s : ℕ) (hsn : s < n) :
    BddAbove {d : ℝ | ∃ (p : ℂ[X]) (a : ℂ),
      IsSendovMinimalDiskPoly n p ∧ p.IsRoot a ∧ d = minHigherDerivDist s p a} := by
  refine ⟨2, ?_⟩
  rintro _ ⟨p, a, hp, ha, rfl⟩
  exact minHigherDerivDist_le_two hp.1 hsn ha

theorem one_le_sendovNormalizedRadius {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n) :
    1 ≤ sendovNormalizedRadius n s := by
  have hn2 : 2 ≤ n := by omega
  apply le_csSup (bddAbove_sendovNormalizedSet n s hsn)
  refine ⟨X ^ n - 1, 1, isSendovMinimalDiskPoly_X_pow_sub_one hn2, ?_, ?_⟩
  · simp [IsRoot.def]
  · exact (minHigherDerivDist_X_pow_sub_one hs1 hsn).symm

theorem sendovNormalizedRadius_le_higherDerivSendovRadius {n s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s < n) :
    sendovNormalizedRadius n s ≤ higherDerivSendovRadius n s := by
  have hn2 : 2 ≤ n := by omega
  have hne : ({d : ℝ | ∃ (p : ℂ[X]) (a : ℂ),
      IsSendovMinimalDiskPoly n p ∧ p.IsRoot a ∧ d = minHigherDerivDist s p a}).Nonempty := by
    refine ⟨1, X ^ n - 1, 1, isSendovMinimalDiskPoly_X_pow_sub_one hn2, by simp [IsRoot.def],
      (minHigherDerivDist_X_pow_sub_one hs1 hsn).symm⟩
  apply csSup_le_csSup (bddAbove_higherDerivSendovSet n s hsn) hne
  rintro _ ⟨p, a, hp, ha, rfl⟩
  exact ⟨p, a, hp.1, ha, rfl⟩

/-- Affine dilation of the minimum `s`-th derivative root distance under `w ↦ u w + c` (`u ≠ 0`). -/
theorem minHigherDerivDist_comp_C_mul_X_add_C {s : ℕ} {p : ℂ[X]} {u c a : ℂ}
    (hu : u ≠ 0) (hs : s < p.natDegree) :
    minHigherDerivDist s (p.comp (C u * X + C c)) ((a - c) / u) =
      minHigherDerivDist s p a / ‖u‖ := by
  let pTilde : ℂ[X] := p.comp (C u * X + C c)
  have hpTilde_deg : pTilde.natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_add_C, natDegree_C_mul hu, natDegree_X, mul_one]
  have hs' : s < pTilde.natDegree := by simpa [hpTilde_deg] using hs
  have hroot_iff : ∀ w : ℂ,
      (higherDeriv s pTilde).IsRoot w ↔ (higherDeriv s p).IsRoot (u * w + c) := by
    intro w
    dsimp [pTilde]
    rw [higherDeriv_comp_C_mul_X_add_C, IsRoot.def, eval_mul, eval_C, eval_comp,
      eval_add, eval_mul, eval_C, eval_X, eval_C, mul_eq_zero, or_iff_right (pow_ne_zero s hu),
      IsRoot.def]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨ζ₀, hζ₀_root, hζ₀_eq⟩ := exists_isRoot_dist_eq_minHigherDerivDist a hs
  obtain ⟨w₀, hw₀_root, hw₀_eq⟩ := exists_isRoot_dist_eq_minHigherDerivDist ((a - c) / u) hs'
  apply le_antisymm
  · have hw_cand : (higherDeriv s pTilde).IsRoot ((ζ₀ - c) / u) := by
      rw [hroot_iff]
      have : u * ((ζ₀ - c) / u) + c = ζ₀ := by
        field_simp [hu]
        ring
      rwa [this]
    calc
      minHigherDerivDist s pTilde ((a - c) / u) ≤ ‖(a - c) / u - (ζ₀ - c) / u‖ :=
        minHigherDerivDist_le_of_isRoot hw_cand
      _ = ‖(a - ζ₀) / u‖ := by congr 1; ring
      _ = ‖a - ζ₀‖ / ‖u‖ := norm_div _ _
      _ = minHigherDerivDist s p a / ‖u‖ := by rw [hζ₀_eq]
  · have hζ_cand : (higherDeriv s p).IsRoot (u * w₀ + c) := (hroot_iff w₀).mp hw₀_root
    have hle := minHigherDerivDist_le_of_isRoot (a := a) hζ_cand
    have hnorm : ‖a - (u * w₀ + c)‖ = ‖u‖ * ‖(a - c) / u - w₀‖ := by
      have halg : a - (u * w₀ + c) = u * ((a - c) / u - w₀) := by
        field_simp [hu]
        ring
      rw [halg, norm_mul]
    rw [div_le_iff₀ hu_pos, mul_comm, ← hw₀_eq, ← hnorm]
    exact hle

/-- **Minimal-Disk Normalization Equivalence**: for every `1 ≤ s < n`, Sendov's minimal-disk
extremal radius `sendovNormalizedRadius n s` equals the closed-unit-disk extremal radius
`higherDerivSendovRadius n s`. -/
theorem sendovNormalizedRadius_eq_higherDerivSendovRadius {n s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s < n) :
    sendovNormalizedRadius n s = higherDerivSendovRadius n s := by
  apply le_antisymm (sendovNormalizedRadius_le_higherDerivSendovRadius hs1 hsn)
  have hn2 : 2 ≤ n := by omega
  have hne : ({d : ℝ | ∃ (p : ℂ[X]) (a : ℂ),
      IsUnitDiskPoly n p ∧ p.IsRoot a ∧ d = minHigherDerivDist s p a}).Nonempty := by
    refine ⟨1, X ^ n - 1, 1, (isSendovMinimalDiskPoly_X_pow_sub_one hn2).1,
      by simp [IsRoot.def], (minHigherDerivDist_X_pow_sub_one hs1 hsn).symm⟩
  apply csSup_le hne
  rintro _ ⟨p, a, hp, ha, rfl⟩
  have h1_le : 1 ≤ sendovNormalizedRadius n s := one_le_sendovNormalizedRadius hs1 hsn
  -- Factor p into linear factors over Fin n
  obtain ⟨z, hp_fac⟩ := exists_fin_roots_of_natDegree n hp.1 hp.2.1
  have hlc_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.1
  have hroot_iff : ∀ w : ℂ, p.IsRoot w ↔ ∃ k : Fin n, w = z k := by
    intro w
    conv_lhs => rw [hp_fac]
    exact isRoot_C_mul_prod_X_sub_C_iff hlc_ne z w
  by_cases hall_eq : ∀ k : Fin n, z k = a
  · -- Degenerate single-root case: p = C c * (X - C a)^n, so p^{(s)}(a) = 0 and distance is 0 ≤ 1
    have hprod_pow : (∏ k : Fin n, (X - C (z k))) = (X - C a) ^ n := by
      have hcongr : (∏ k : Fin n, (X - C (z k))) = ∏ _k : Fin n, (X - C a) := by
        apply Finset.prod_congr rfl
        intro k _
        rw [hall_eq k]
      rw [hcongr, Finset.prod_const, Finset.card_fin]
    have hp_pow : p = C p.leadingCoeff * (X - C a) ^ n := by
      conv_lhs => rw [hp_fac]
      rw [hprod_pow]
    have ha_sroot : (higherDeriv s p).IsRoot a := by
      have hp_comp : p = C p.leadingCoeff * ((X : ℂ[X]) ^ n).comp (X - C a) := by
        conv_lhs => rw [hp_pow]
        rw [pow_comp, X_comp]
      have hlin : (X - C a : ℂ[X]) = C 1 * X + C (-a) := by simp [sub_eq_add_neg]
      conv in (higherDeriv s p) => rw [hp_comp]
      rw [hlin, higherDeriv_C_mul, higherDeriv_comp_C_mul_X_add_C,
        higherDeriv_X_pow n (Nat.le_of_lt hsn)]
      simp [IsRoot.def, show n - s ≠ 0 by omega]
    have hdist0 : minHigherDerivDist s p a ≤ 0 := by
      simpa using minHigherDerivDist_le_of_isRoot (a := a) ha_sroot
    linarith
  · -- Non-degenerate case: p has ≥ 2 distinct roots; take minimum enclosing disk D(c_*, R_*)
    push Not at hall_eq
    obtain ⟨k₁, hk₁_ne⟩ := hall_eq
    let S : Finset ℂ := Finset.univ.image z
    have hS_ne : S.Nonempty := by
      refine ⟨a, Finset.mem_image.mpr ?_⟩
      obtain ⟨k₀, rfl⟩ := (hroot_iff a).mp ha
      exact ⟨k₀, Finset.mem_univ _, rfl⟩
    have ha_mem : a ∈ S := by
      obtain ⟨k₀, rfl⟩ := (hroot_iff a).mp ha
      exact Finset.mem_image_of_mem z (Finset.mem_univ k₀)
    have hzk₁_mem : z k₁ ∈ S := Finset.mem_image_of_mem z (Finset.mem_univ k₁)
    have hS_unit : ∀ w ∈ S, ‖w‖ ≤ 1 := by
      intro w hw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      exact hp.2.2 (z k) ((hroot_iff (z k)).mpr ⟨k, rfl⟩)
    let f : ℂ → ℝ := fun c => S.sup' hS_ne (fun w => ‖w - c‖)
    have hf_cont : Continuous f := by
      have hf_eq : f = S.sup' hS_ne (fun w c => ‖w - c‖) := by
        ext c
        simp [f, Finset.sup'_apply]
      rw [hf_eq]
      apply Continuous.finset_sup' hS_ne
      intro w _
      exact (continuous_const.sub continuous_id).norm
    have hball_ne : (Metric.closedBall (0 : ℂ) 2).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    obtain ⟨c_star, hc_mem, hc_min⟩ :=
      (isCompact_closedBall (0 : ℂ) 2).exists_isMinOn hball_ne hf_cont.continuousOn
    let R_star : ℝ := f c_star
    have hf0 : f 0 ≤ 1 := by
      dsimp [f]
      rw [Finset.sup'_le_iff]
      intro w hw
      simpa using hS_unit w hw
    have hR_le_one : R_star ≤ 1 := by
      have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 2 :=
        Metric.mem_closedBall_self (by norm_num)
      exact le_trans (hc_min h0_mem) hf0
    have hf_global : ∀ c : ℂ, R_star ≤ f c := by
      intro c
      by_cases hc2 : c ∈ Metric.closedBall (0 : ℂ) 2
      · exact hc_min hc2
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hc2
        have hgt : 1 < ‖a - c‖ := by
          have ha1 : ‖a‖ ≤ 1 := hS_unit a ha_mem
          have htri : ‖c‖ ≤ ‖a - c‖ + ‖a‖ := by
            calc
              ‖c‖ = ‖(c - a) + a‖ := by congr 1; ring
              _ ≤ ‖c - a‖ + ‖a‖ := norm_add_le _ _
              _ = ‖a - c‖ + ‖a‖ := by rw [norm_sub_rev]
          linarith
        have hfc : ‖a - c‖ ≤ f c :=
          Finset.le_sup' (f := fun w => ‖w - c‖) ha_mem
        linarith
    have hR_pos : 0 < R_star := by
      have ha_le : ‖a - c_star‖ ≤ R_star :=
        Finset.le_sup' (f := fun w => ‖w - c_star‖) ha_mem
      have hk₁_le : ‖z k₁ - c_star‖ ≤ R_star :=
        Finset.le_sup' (f := fun w => ‖w - c_star‖) hzk₁_mem
      have hdiff_pos : 0 < ‖z k₁ - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hk₁_ne)
      have htri : ‖z k₁ - a‖ ≤ ‖z k₁ - c_star‖ + ‖a - c_star‖ := by
        have hsplit : z k₁ - a = (z k₁ - c_star) - (a - c_star) := by ring
        rw [hsplit]
        exact norm_sub_le _ _
      linarith
    -- Rescale pTilde(w) = p(R_* w + c_*)
    let u : ℂ := (R_star : ℂ)
    have hu_ne : u ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hu_norm : ‖u‖ = R_star := by
      dsimp [u]
      rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    let pTilde : ℂ[X] := p.comp (C u * X + C c_star)
    have hpTilde_deg : pTilde.natDegree = n := by
      rw [natDegree_comp, natDegree_add_C, natDegree_C_mul hu_ne, natDegree_X, mul_one, hp.2.1]
    have hpTilde_ne : pTilde ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hpTilde_deg
      omega
    have hpTilde_min : IsSendovMinimalDiskPoly n pTilde := by
      refine ⟨⟨hpTilde_ne, hpTilde_deg, ?_⟩, ?_⟩
      · intro w hw
        have hpw : p.IsRoot (u * w + c_star) := by
          simpa [pTilde, IsRoot.def, eval_comp, eval_add, eval_mul, eval_C, eval_X] using hw
        obtain ⟨k, hk_eq⟩ := (hroot_iff _).mp hpw
        have hzk_mem : z k ∈ S := Finset.mem_image_of_mem z (Finset.mem_univ k)
        have hzk_le : ‖z k - c_star‖ ≤ R_star :=
          Finset.le_sup' (f := fun x => ‖x - c_star‖) hzk_mem
        rw [← hk_eq, add_sub_cancel_right, norm_mul, hu_norm] at hzk_le
        exact le_of_mul_le_mul_left (by simpa using hzk_le) hR_pos
      · intro c' r' hr' hball'
        have hfc : f (u * c' + c_star) ≤ R_star * r' := by
          dsimp [f]
          rw [Finset.sup'_le_iff]
          intro x hx
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          have hroot_tilde : pTilde.IsRoot ((z k - c_star) / u) := by
            rw [IsRoot.def]
            dsimp [pTilde]
            rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
            have : u * ((z k - c_star) / u) + c_star = z k := by
              field_simp [hu_ne]
              ring
            rw [this]
            exact (hroot_iff (z k)).mpr ⟨k, rfl⟩
          have hbound := hball' _ hroot_tilde
          have hnorm_eq : ‖z k - (u * c' + c_star)‖ = R_star * ‖(z k - c_star) / u - c'‖ := by
            have halg : z k - (u * c' + c_star) = u * ((z k - c_star) / u - c') := by
              field_simp [hu_ne]
              ring
            rw [halg, norm_mul, hu_norm]
          rw [hnorm_eq]
          exact mul_le_mul_of_nonneg_left hbound hR_pos.le
        have hmin_global := hf_global (u * c' + c_star)
        nlinarith
    have ha_tilde : pTilde.IsRoot ((a - c_star) / u) := by
      rw [IsRoot.def]
      dsimp [pTilde]
      rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
      have : u * ((a - c_star) / u) + c_star = a := by
        field_simp [hu_ne]
        ring
      rw [this]
      exact ha
    have hdist_scale :
        minHigherDerivDist s pTilde ((a - c_star) / u) = minHigherDerivDist s p a / R_star := by
      rw [← hu_norm]
      exact minHigherDerivDist_comp_C_mul_X_add_C hu_ne (by simpa [hp.2.1] using hsn)
    have hle_sup : minHigherDerivDist s pTilde ((a - c_star) / u) ≤ sendovNormalizedRadius n s := by
      apply le_csSup (bddAbove_sendovNormalizedSet n s hsn)
      exact ⟨pTilde, (a - c_star) / u, hpTilde_min, ha_tilde, rfl⟩
    have hdist_nn : 0 ≤ minHigherDerivDist s p a := minHigherDerivDist_nonneg s p a
    have hdiv_ge : minHigherDerivDist s p a ≤ minHigherDerivDist s p a / R_star := by
      rw [le_div_iff₀ hR_pos]
      nlinarith
    linarith

end TruthMines.HigherDerivativeSendovAsymptotics
