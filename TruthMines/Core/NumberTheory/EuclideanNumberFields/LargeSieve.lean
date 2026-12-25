module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Trace.Basic
public import TruthMines.Core.NumberTheory.EuclideanNumberFields.Defs

/-!
# Multidimensional Large Sieve and Wilson's Missing-Residue Bound for Number Fields

This module proves Wilson's large-sieve missing-residue inequality (`Harper 2004`, Proposition 9 and
Corollary 9.1) for degree-1 prime ideals in a Principal Ideal Domain ring of integers `𝓞 K`.
Unlike `TruthMines.Core.NumberTheory.Analytic.LargeSieve` (which formalizes the sharp 1-dimensional
additive and arithmetic large sieves over `ℤ` and `ℝ / ℤ` via the generalized Hilbert inequality),
this module provides a multidimensional discrete-grid torus large sieve (`torus_large_sieve`) over
`(ℝ / ℤ)^n` tailored to coordinate boxes of integral bases of `𝓞 K`:

1. **Discrete Torus Parseval & Taylor-Series Large Sieve (`torus_large_sieve`)**:
   Rounds `δ`-separated points `t r ∈ ℝ^n` modulo `ℤ^n` onto the injective discrete grid
   `Fin n → Fin L` of modulus `L = max (16 * n * (N + 1)) (⌈4 / δ⌉₊ + 1)`, expands the residual
   exponential shift `exp(2πi ⟨m, Δ_r⟩)` in its convergent power series, and applies Cauchy–Schwarz
   together with exact discrete Fourier orthogonality on `(ℤ / Lℤ)^n`.
2. **Dirichlet Unit-Lattice Balancing (`exists_unit_balanced_generator`)**:
   Uses `NumberField.Units.unitLattice K` together with Cramer's rule on `Algebra.traceMatrix`
   to choose for every nonzero `β₀ ∈ 𝓞 K` an associate `u * β₀` whose `RingOfIntegers.basis K`
   integer coordinates are `O_K(|N(β₀)|^{1/n})`.
3. **Dual-Trace Spacing & Missing-Residue Large Sieve (`wilson_degree_one_missing_classes_sum_le`)**:
   Embeds additive characters of `𝓞 K ⧸ 𝔭.asIdeal ≃+* ZMod p` (`N𝔭 = p` prime) into `(ℝ/ℤ)^n`,
   proves `c_K Q^{-2/n}` well-spacing via the adjugate trace linear form and principal-ideal
   divisibility `(q : 𝓞 K) ∣ ξ * α_I`, and deduces Corollary 9.1 via Plancherel on `ZMod p`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EuclideanNumberFields

open scoped Classical BigOperators Matrix
open NumberField NumberField.InfinitePlace Module

/-! ## Section 1: Discrete Fourier Orthogonality on `(Fin n → Fin L)` and Torus Large Sieve -/

private lemma fourierChar_coe_int (k : ℤ) : (Real.fourierChar (k : ℝ) : ℂ) = 1 := by
  rw [Real.fourierChar_apply]
  have h : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- 1D discrete Fourier orthogonality modulo `L ≥ 1`:
`∑ j : Fin L, (Real.fourierChar (d * j / L) : ℂ) = L` if `(L : ℤ) ∣ d`, and `0` otherwise. -/
private lemma sum_fourierChar_fin_div {L : ℕ} (hL : 1 ≤ L) (d : ℤ) :
    (∑ j : Fin L, (Real.fourierChar ((d : ℝ) * (j.val : ℝ) / (L : ℝ)) : ℂ)) =
      if (L : ℤ) ∣ d then (L : ℂ) else 0 := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := (Real.fourierChar ((d : ℝ) / (L : ℝ)) : ℂ)
  have hterm : ∀ j : Fin L,
      (Real.fourierChar ((d : ℝ) * (j.val : ℝ) / (L : ℝ)) : ℂ) = ζ ^ j.val := by
    intro j
    induction j.val with
    | zero => simp
    | succ k ih =>
      have hsplit : (d : ℝ) * ((k + 1 : ℕ) : ℝ) / (L : ℝ) =
          (d : ℝ) * (k : ℝ) / (L : ℝ) + (d : ℝ) / (L : ℝ) := by
        push_cast; ring
      rw [hsplit, AddChar.map_add_eq_mul, Circle.coe_mul, pow_succ]
      congr 1
  have hsum_range :
      (∑ j : Fin L, (Real.fourierChar ((d : ℝ) * (j.val : ℝ) / (L : ℝ)) : ℂ)) =
        ∑ k ∈ Finset.range L, ζ ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (Real.fourierChar ((d : ℝ) * (k : ℝ) / (L : ℝ)) : ℂ)) L]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact hterm ⟨k, Finset.mem_range.mp hk⟩
  rw [hsum_range]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, hq⟩
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hdiv : (d : ℝ) / (L : ℝ) = (q : ℝ) := by
        rw [hq]; push_cast; field_simp [hL_ne]
      rw [hdiv]
      exact fourierChar_coe_int q
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [show ζ = Complex.exp (((2 * Real.pi * ((d : ℝ) / (L : ℝ)) : ℝ) : ℂ) * Complex.I) from
        Real.fourierChar_apply _, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdivC : (((d : ℝ) / (L : ℝ) : ℝ) : ℂ) = (q : ℂ) :=
        mul_left_cancel₀ hpi (by push_cast at hq ⊢; linear_combination hq)
      have hdivR : (d : ℝ) / (L : ℝ) = (q : ℝ) := by exact_mod_cast hdivC
      apply hdvd
      refine ⟨q, ?_⟩
      have hR : (d : ℝ) = (L : ℝ) * (q : ℝ) := by
        have := congrArg (· * (L : ℝ)) hdivR
        field_simp [hL_ne] at this
        linarith
      exact_mod_cast hR
    rw [geom_sum_eq hζ_ne]
    have hζL : ζ ^ L = 1 := by
      have hpow : ∀ k : ℕ, ζ ^ k = (Real.fourierChar ((d : ℝ) * (k : ℝ) / (L : ℝ)) : ℂ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
          congr 2; push_cast; ring
      rw [hpow L]
      have hdiv : (d : ℝ) * (L : ℝ) / (L : ℝ) = (d : ℝ) := by field_simp [hL_ne]
      rw [hdiv]
      exact fourierChar_coe_int d
    simp [hζL]

/-- Integer cube `[-N, N]^n` in `Fin n → ℤ`. -/
def intBox (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ)

lemma mem_intBox_iff {n N : ℕ} {m : Fin n → ℤ} :
    m ∈ intBox n N ↔ ∀ j : Fin n, -(N : ℤ) ≤ m j ∧ m j ≤ (N : ℤ) := by
  simp [intBox, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Exact discrete Parseval identity on `(Fin n → Fin L)` for frequencies in `intBox n N` when
`2 * N < L`. -/
private lemma discrete_grid_parseval {n N L : ℕ} (hNL : 2 * N < L)
    (b : (Fin n → ℤ) → ℂ) :
    (∑ g : (Fin n → Fin L),
        ‖∑ m ∈ intBox n N,
          b m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ)‖ ^ 2) =
      ((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖b m‖ ^ 2 := by
  have hL : 1 ≤ L := by omega
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  have hnorm_sq : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * starRingEnd ℂ z :=
    fun z => (Complex.mul_conj z).symm
  have hconj_fc : ∀ θ : ℝ, starRingEnd ℂ (Real.fourierChar θ : ℂ) = (Real.fourierChar (-θ) : ℂ) := fun θ => by rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  simp_rw [hnorm_sq, map_sum, map_mul, hconj_fc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin n → Fin L))]
  have hinner :
      ∀ m₁ ∈ intBox n N, ∀ m₂ ∈ intBox n N,
        (∑ g : (Fin n → Fin L),
          (b m₁ * (Real.fourierChar (∑ j : Fin n, (m₁ j : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ)) *
            ((starRingEnd ℂ) (b m₂) *
              (Real.fourierChar (-(∑ j : Fin n, (m₂ j : ℝ) * ((g j).val : ℝ) / (L : ℝ))) : ℂ))) =
          if m₁ = m₂ then ((L : ℂ) ^ n) * (b m₁ * (starRingEnd ℂ) (b m₁)) else 0 := by
    intro m₁ hm₁ m₂ hm₂
    have hpull :
        (∑ g : (Fin n → Fin L),
          (b m₁ * (Real.fourierChar (∑ j : Fin n, (m₁ j : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ)) *
            ((starRingEnd ℂ) (b m₂) *
              (Real.fourierChar (-(∑ j : Fin n, (m₂ j : ℝ) * ((g j).val : ℝ) / (L : ℝ))) : ℂ))) =
        (b m₁ * (starRingEnd ℂ) (b m₂)) *
          ∑ g : (Fin n → Fin L),
            ∏ j : Fin n, (Real.fourierChar (((m₁ j - m₂ j : ℤ) : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hexp_prod :
          (Real.fourierChar (∑ j : Fin n, (m₁ j : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ) *
            (Real.fourierChar (-(∑ j : Fin n, (m₂ j : ℝ) * ((g j).val : ℝ) / (L : ℝ))) : ℂ) =
          ∏ j : Fin n, (Real.fourierChar (((m₁ j - m₂ j : ℤ) : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        have hsum_diff :
            (∑ j : Fin n, (m₁ j : ℝ) * ((g j).val : ℝ) / (L : ℝ)) +
              -(∑ j : Fin n, (m₂ j : ℝ) * ((g j).val : ℝ) / (L : ℝ)) =
            ∑ j : Fin n, ((m₁ j - m₂ j : ℤ) : ℝ) * ((g j).val : ℝ) / (L : ℝ) := by
          rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        rw [hsum_diff]
        clear hsum_diff
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, Circle.coe_mul, ih]
      calc
        (b m₁ * (Real.fourierChar (∑ j : Fin n, (m₁ j : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ)) *
            ((starRingEnd ℂ) (b m₂) *
              (Real.fourierChar (-(∑ j : Fin n, (m₂ j : ℝ) * ((g j).val : ℝ) / (L : ℝ))) : ℂ))
          = (b m₁ * (starRingEnd ℂ) (b m₂)) *
              ((Real.fourierChar (∑ j : Fin n, (m₁ j : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ) *
                (Real.fourierChar (-(∑ j : Fin n, (m₂ j : ℝ) * ((g j).val : ℝ) / (L : ℝ))) : ℂ)) := by ring
        _ = _ := by rw [hexp_prod]
    rw [hpull]
    have hpi_prod :
        (∑ g : (Fin n → Fin L),
          ∏ j : Fin n, (Real.fourierChar (((m₁ j - m₂ j : ℤ) : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ)) =
        ∏ j : Fin n, ∑ k : Fin L, (Real.fourierChar (((m₁ j - m₂ j : ℤ) : ℝ) * (k.val : ℝ) / (L : ℝ)) : ℂ) := by
      simpa [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin L)))
          (fun j (k : Fin L) => (Real.fourierChar (((m₁ j - m₂ j : ℤ) : ℝ) * (k.val : ℝ) / (L : ℝ)) : ℂ))).symm
    rw [hpi_prod]
    have hdvd_iff : ∀ j : Fin n, (L : ℤ) ∣ (m₁ j - m₂ j) ↔ m₁ j = m₂ j := by
      intro j
      have h1 := mem_intBox_iff.mp hm₁ j
      have h2 := mem_intBox_iff.mp hm₂ j
      constructor
      · rintro ⟨q, hq⟩
        have hlt : -(L : ℤ) < m₁ j - m₂ j ∧ m₁ j - m₂ j < (L : ℤ) := by omega
        rw [hq] at hlt
        have hLZ : (0 : ℤ) < (L : ℤ) := by omega
        have hq0 : q = 0 := by nlinarith
        subst hq0
        omega
      · intro heq; simp [heq]
    by_cases heq : m₁ = m₂
    · subst heq
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
      have hprodL :
          (∏ j : Fin n, ∑ k : Fin L, (Real.fourierChar (((m₁ j - m₁ j : ℤ) : ℝ) * (k.val : ℝ) / (L : ℝ)) : ℂ)) =
            (L : ℂ) ^ n := by
        simp
      rw [hprodL]
      ring
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (heq h))]
      have hex_ne : ∃ j : Fin n, m₁ j ≠ m₂ j := by
        by_contra hall
        push Not at hall
        exact heq (funext hall)
      obtain ⟨j₀, hj₀⟩ := hex_ne
      have hzero :
          (∏ j : Fin n, ∑ k : Fin L,
            (Real.fourierChar (((m₁ j - m₂ j : ℤ) : ℝ) * (k.val : ℝ) / (L : ℝ)) : ℂ)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [sum_fourierChar_fin_div hL]
        have hndvd : ¬ ((L : ℤ) ∣ (m₁ j₀ - m₂ j₀)) := (hdvd_iff j₀).not.mpr hj₀
        exact ite_eq_right_iff.mpr fun h => False.elim (hndvd h)
      rw [hzero, mul_zero]
  calc
    (∑ x ∈ intBox n N, ∑ y ∈ intBox n N, ∑ g : Fin n → Fin L,
        (b x * (Real.fourierChar (∑ j : Fin n, (x j : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ)) *
          ((starRingEnd ℂ) (b y) *
            (Real.fourierChar (-(∑ j : Fin n, (y j : ℝ) * ((g j).val : ℝ) / (L : ℝ))) : ℂ)))
      = ∑ x ∈ intBox n N, ∑ y ∈ intBox n N,
          if x = y then ((L : ℂ) ^ n) * (b x * (starRingEnd ℂ) (b x)) else 0 := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hinner x hx y hy
    _ = ∑ x ∈ intBox n N, ((L : ℂ) ^ n) * (b x * (starRingEnd ℂ) (b x)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [hx]

/-- Expansion `(∑ j : Fin n, x j) ^ k = ∑ idx : Fin k → Fin n, ∏ s : Fin k, x (idx s)`. -/
private lemma sum_fin_pow_eq_sum_pi {R : Type*} [CommSemiring R] {n : ℕ}
    (x : Fin n → R) (k : ℕ) :
    (∑ j : Fin n, x j) ^ k = ∑ idx : (Fin k → Fin n), ∏ s : Fin k, x (idx s) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let e : Fin n × (Fin k → Fin n) ≃ (Fin (k + 1) → Fin n) :=
      Fin.consEquiv fun _ => Fin n
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.prod_univ_succ]
    simp [e]

/-- Weighted Cauchy–Schwarz for nonnegative series `(∑' k, w k * Y k)^2 ≤ (∑' k, w k) * (∑' k, w k * Y k^2)`. -/
private lemma tsum_mul_sq_le_tsum_mul_tsum_sq {w Y : ℕ → ℝ}
    (hw_nn : ∀ k, 0 ≤ w k) (hY_nn : ∀ k, 0 ≤ Y k)
    (hw_sum : Summable w) (hwY2_sum : Summable (fun k => w k * Y k ^ 2)) :
    Summable (fun k => w k * Y k) ∧
      (∑' k, w k * Y k) ^ 2 ≤ (∑' k, w k) * (∑' k, w k * Y k ^ 2) := by
  have hwY_sum : Summable (fun k => w k * Y k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hw_nn k) (hY_nn k))
      (fun k => ?_) (hw_sum.add hwY2_sum)
    have hsq : 0 ≤ w k * Y k ^ 2 - 2 * (w k * Y k) + w k := by
      have h := mul_nonneg (hw_nn k) (sq_nonneg (Y k - 1))
      convert h using 1; ring
    have hwY_nn : 0 ≤ w k * Y k := mul_nonneg (hw_nn k) (hY_nn k)
    linarith
  refine ⟨hwY_sum, ?_⟩
  have hfinite : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, w k * Y k) ^ 2 ≤ (∑' k, w k) * (∑' k, w k * Y k ^ 2) := by
    intro K
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
      (fun k => Real.sqrt (w k)) (fun k => Real.sqrt (w k) * Y k)
    have h1 : (∑ k ∈ Finset.range K, Real.sqrt (w k) * (Real.sqrt (w k) * Y k)) =
        ∑ k ∈ Finset.range K, w k * Y k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn k)]
    have h2 : (∑ k ∈ Finset.range K, Real.sqrt (w k) ^ 2) = ∑ k ∈ Finset.range K, w k := by
      refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hw_nn k)
    have h3 : (∑ k ∈ Finset.range K, (Real.sqrt (w k) * Y k) ^ 2) =
        ∑ k ∈ Finset.range K, w k * Y k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => by
        rw [mul_pow, Real.sq_sqrt (hw_nn k)]
    rw [h1, h2, h3] at hcs
    have hle1 : ∑ k ∈ Finset.range K, w k ≤ ∑' k, w k :=
      hw_sum.sum_le_tsum (Finset.range K) (fun k _ => hw_nn k)
    have hle2 : ∑ k ∈ Finset.range K, w k * Y k ^ 2 ≤ ∑' k, w k * Y k ^ 2 :=
      hwY2_sum.sum_le_tsum (Finset.range K) (fun k _ => mul_nonneg (hw_nn k) (sq_nonneg _))
    calc
      (∑ k ∈ Finset.range K, w k * Y k) ^ 2
        ≤ (∑ k ∈ Finset.range K, w k) * (∑ k ∈ Finset.range K, w k * Y k ^ 2) := hcs
      _ ≤ (∑' k, w k) * (∑' k, w k * Y k ^ 2) :=
        mul_le_mul hle1 hle2
          (Finset.sum_nonneg fun k _ => mul_nonneg (hw_nn k) (sq_nonneg _))
          (tsum_nonneg hw_nn)
  have htend : Filter.Tendsto (fun K => (∑ k ∈ Finset.range K, w k * Y k) ^ 2)
      Filter.atTop (nhds ((∑' k, w k * Y k) ^ 2)) :=
    (hwY_sum.hasSum.tendsto_sum_nat).pow 2
  exact le_of_tendsto' htend hfinite

/-- **Multidimensional Torus Large Sieve Inequality**:
for `δ`-separated points `t r ∈ ℝ^n` modulo `ℤ^n` and any trigonometric polynomial supported on
`intBox n N`, the `ℓ²` sum over `r ∈ R` is bounded by `4 * L^n * ∑ m, ‖a m‖^2` with
`L = max (16 * n * (N + 1)) (⌈4 / δ⌉₊ + 1)`. -/
theorem torus_large_sieve {α : Type*} {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (R : Finset α) (t : α → (Fin n → ℝ))
    (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ z : Fin n → ℤ,
      ∃ j : Fin n, δ ≤ |t r j - t s j - (z j : ℝ)|)
    (a : (Fin n → ℤ) → ℂ) :
    (∑ r ∈ R,
        ‖∑ m ∈ intBox n N, a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t r j) : ℂ)‖ ^ 2) ≤
      4 * ((max (16 * n * (N + 1)) (Nat.ceil (4 / δ) + 1) : ℕ) : ℝ) ^ n *
        ∑ m ∈ intBox n N, ‖a m‖ ^ 2 := by
  let L : ℕ := max (16 * n * (N + 1)) (Nat.ceil (4 / δ) + 1)
  have hL_ge1 : 16 * n * (N + 1) ≤ L := le_max_left _ _
  have hL_ge2 : Nat.ceil (4 / δ) + 1 ≤ L := le_max_right _ _
  have hL_pos : 0 < L := by positivity
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have h2NL : 2 * N < L := by nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let kVec : α → Fin n → ℤ := fun r j => ⌊(L : ℝ) * t r j + 1 / 2⌋
  let ΔVec : α → Fin n → ℝ := fun r j => t r j - (kVec r j : ℝ) / (L : ℝ)
  have hΔ_le : ∀ r : α, ∀ j : Fin n, |ΔVec r j| ≤ 1 / (2 * (L : ℝ)) := by
    intro r j
    dsimp [ΔVec, kVec]
    set M_fl : ℤ := ⌊(L : ℝ) * t r j + 1 / 2⌋
    have h1 : (M_fl : ℝ) ≤ (L : ℝ) * t r j + 1 / 2 := Int.floor_le _
    have h2 : (L : ℝ) * t r j + 1 / 2 < (M_fl : ℝ) + 1 := Int.lt_floor_add_one _
    have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have h2L_R : (0 : ℝ) < 2 * (L : ℝ) := by linarith
    have hdiff_id : t r j - (M_fl : ℝ) / (L : ℝ) = ((L : ℝ) * t r j - (M_fl : ℝ)) / (L : ℝ) := by
      field_simp [hL_ne]
    rw [hdiff_id, abs_le]
    constructor
    · rw [show -(1 / (2 * (L : ℝ))) = (-1) / (2 * (L : ℝ)) by ring,
        div_le_div_iff₀ h2L_R hL_R]
      nlinarith
    · rw [div_le_div_iff₀ hL_R h2L_R]
      nlinarith
  let gridPt : α → (Fin n → Fin L) := fun r j =>
    ⟨((kVec r j) % (L : ℤ)).toNat, by
      have hmod_lt : (kVec r j) % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hmod_nn : 0 ≤ (kVec r j) % (L : ℤ) := Int.emod_nonneg _ (by omega)
      omega⟩
  have hgrid_inj : Set.InjOn gridPt (R : Set α) := by
    intro r hr s hs heq
    by_contra hrs
    let z : Fin n → ℤ := fun j => (kVec r j / (L : ℤ)) - (kVec s j / (L : ℤ))
    obtain ⟨j₀, hj₀⟩ := hsep r hr s hs hrs z
    have hmod_eq : kVec r j₀ % (L : ℤ) = kVec s j₀ % (L : ℤ) := by
      have hfin := congrFun heq j₀
      have hnat : ((kVec r j₀ % (L : ℤ)).toNat : ℤ) = ((kVec s j₀ % (L : ℤ)).toNat : ℤ) :=
        congrArg (fun x : Fin L => (x.val : ℤ)) hfin
      have hnn1 : 0 ≤ kVec r j₀ % (L : ℤ) := Int.emod_nonneg _ (by omega)
      have hnn2 : 0 ≤ kVec s j₀ % (L : ℤ) := Int.emod_nonneg _ (by omega)
      rwa [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at hnat
    have hk_diff : kVec r j₀ - kVec s j₀ = (L : ℤ) * z j₀ := by
      dsimp [z]
      have h1 := (Int.mul_ediv_add_emod (kVec r j₀) (L : ℤ)).symm
      have h2 := (Int.mul_ediv_add_emod (kVec s j₀) (L : ℤ)).symm
      linarith
    have hdiff_eq : t r j₀ - t s j₀ - (z j₀ : ℝ) = ΔVec r j₀ - ΔVec s j₀ := by
      dsimp [ΔVec]
      have hkR : (kVec r j₀ : ℝ) - (kVec s j₀ : ℝ) = (L : ℝ) * (z j₀ : ℝ) := by
        exact_mod_cast hk_diff
      field_simp [hL_ne]
      linarith
    have habs_le : |t r j₀ - t s j₀ - (z j₀ : ℝ)| ≤ 1 / (L : ℝ) := by
      rw [hdiff_eq]
      calc
        |ΔVec r j₀ - ΔVec s j₀| ≤ |ΔVec r j₀| + |ΔVec s j₀| := abs_sub _ _
        _ ≤ 1 / (2 * (L : ℝ)) + 1 / (2 * (L : ℝ)) := add_le_add (hΔ_le r j₀) (hΔ_le s j₀)
        _ = 1 / (L : ℝ) := by field_simp [hL_ne]; ring
    have h1L_lt : 1 / (L : ℝ) < δ := by
      have hceil : 4 / δ < (L : ℝ) := by
        have h1 : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (4 / δ) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL_ge2
        linarith
      have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hmul : 4 < (L : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hceil
      rw [div_lt_iff₀ hL_R]
      linarith
    linarith
  -- Shifted Fourier modes `S_{k, idx}(g)`
  let coeffShift : ∀ (k : ℕ), (Fin k → Fin n) → (Fin n → ℤ) → ℂ :=
    fun _ idx m => a m * ∏ s, (((m (idx s) : ℝ) / (N : ℝ) : ℝ) : ℂ)
  let gridPoly : ∀ (k : ℕ), (Fin k → Fin n) → (Fin n → Fin L) → ℂ :=
    fun k idx g =>
      ∑ m ∈ intBox n N,
        coeffShift k idx m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((g j).val : ℝ) / (L : ℝ)) : ℂ)
  let ρ : ℝ := Real.pi * (N : ℝ) / (L : ℝ)
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hnρ_le : (n : ℝ) * ρ ≤ 1 / 4 := by
    dsimp [ρ]
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have h16 : 16 * (n : ℝ) * (N : ℝ) ≤ (L : ℝ) := by
      have : 16 * n * N ≤ L := by nlinarith
      exact_mod_cast this
    have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hnN_nn : 0 ≤ (n : ℝ) * (N : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hL_R]
    have hprod : (n : ℝ) * (Real.pi * (N : ℝ)) ≤ 4 * ((n : ℝ) * (N : ℝ)) := by
      calc
        (n : ℝ) * (Real.pi * (N : ℝ)) = Real.pi * ((n : ℝ) * (N : ℝ)) := by ring
        _ ≤ 4 * ((n : ℝ) * (N : ℝ)) := mul_le_mul_of_nonneg_right hpi hnN_nn
    linarith
  let w : ℕ → ℝ := fun k => ((n : ℝ) * ρ) ^ k / (k.factorial : ℝ)
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by dsimp [w]; positivity
  have hw_sum : Summable w := Real.summable_pow_div_factorial ((n : ℝ) * ρ)
  have hw_tsum_le2 : (∑' k, w k) ≤ 2 := by
    have hexp_eq : (∑' k, w k) = Real.exp ((n : ℝ) * ρ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ((n : ℝ) * ρ)).symm
    rw [hexp_eq]
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hpos : (0 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by norm_num, Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀ hpos]
      linarith
    exact (Real.exp_le_exp.mpr (hnρ_le.trans (by norm_num))).trans hexp_half
  -- Uniform bound on `‖gridPoly k idx g‖` so series are summable
  let M_sup : ℝ := (intBox n N).card * ∑ m ∈ intBox n N, ‖a m‖
  have hgridPoly_bound : ∀ k idx g, ‖gridPoly k idx g‖ ≤ ∑ m ∈ intBox n N, ‖a m‖ := by
    intro k idx g
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [norm_mul, Circle.norm_coe, mul_one]
    dsimp [coeffShift]
    rw [norm_mul, norm_prod]
    have hprod1 : (∏ s : Fin k, ‖(((m (idx s) : ℝ) / (N : ℝ) : ℝ) : ℂ)‖) ≤ 1 := by
      calc
        (∏ s : Fin k, ‖(((m (idx s) : ℝ) / (N : ℝ) : ℝ) : ℂ)‖)
          ≤ ∏ _s : Fin k, (1 : ℝ) := by
            gcongr with s _
            rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos, div_le_one hN_pos]
            have hm_box := mem_intBox_iff.mp hm (idx s)
            rw [abs_le]
            exact ⟨by exact_mod_cast hm_box.1, by exact_mod_cast hm_box.2⟩
        _ = 1 := by simp
    exact mul_le_of_le_one_right (norm_nonneg _) hprod1
  -- Pointwise Taylor bound for each `r ∈ R`
  have hpointwise :
      ∀ r ∈ R,
        ‖∑ m ∈ intBox n N, a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t r j) : ℂ)‖ ^ 2 ≤
          2 * ∑' k : ℕ, (ρ ^ k / (k.factorial : ℝ)) *
            ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2 := by
    intro r _
    have hsplit_r :
        (∑ m ∈ intBox n N, a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t r j) : ℂ)) =
          ∑ m ∈ intBox n N,
            a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
              Complex.exp (∑ j : Fin n,
                (2 * Real.pi * Complex.I * (((m j : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
                  (((N : ℝ) * ΔVec r j : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hphase :
          (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t r j) : ℂ) =
            (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
              (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ΔVec r j) : ℂ) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
        have hdiff_int :
            (∑ j : Fin n, (m j : ℝ) * t r j) -
              ((∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) +
                ∑ j : Fin n, (m j : ℝ) * ΔVec r j) =
            ((∑ j : Fin n, m j * (kVec r j / (L : ℤ)) : ℤ) : ℝ) := by
          push_cast
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmod_nn : 0 ≤ kVec r j % (L : ℤ) := Int.emod_nonneg _ (by omega)
          have hgrid_val : ((gridPt r j).val : ℝ) = ((kVec r j % (L : ℤ) : ℤ) : ℝ) := by
            have : ((gridPt r j).val : ℤ) = kVec r j % (L : ℤ) := Int.toNat_of_nonneg hmod_nn
            exact_mod_cast this
          have hdiv_mod : (kVec r j : ℝ) =
              (L : ℝ) * ((kVec r j / (L : ℤ) : ℤ) : ℝ) + ((kVec r j % (L : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast (Int.mul_ediv_add_emod (kVec r j) (L : ℤ)).symm
          rw [hgrid_val]
          dsimp [ΔVec]
          field_simp [hL_ne]
          linear_combination (m j : ℝ) * hdiv_mod
        have hadd_eq :
            (∑ j : Fin n, (m j : ℝ) * t r j) =
              ((∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) +
                ∑ j : Fin n, (m j : ℝ) * ΔVec r j) +
              ((∑ j : Fin n, m j * (kVec r j / (L : ℤ)) : ℤ) : ℝ) := by
          linarith
        rw [hadd_eq, AddChar.map_add_eq_mul, Circle.coe_mul, fourierChar_coe_int, mul_one]
      rw [hphase, mul_assoc]
      congr 2
      rw [Real.fourierChar_apply]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN_neC]
    rw [hsplit_r]
    -- Expand `Complex.exp` via `NormedSpace.exp_eq_tsum_div`
    let z_m : (Fin n → ℤ) → ℂ := fun m =>
      ∑ j : Fin n,
        (2 * Real.pi * Complex.I * (((m j : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
          (((N : ℝ) * ΔVec r j : ℝ) : ℂ)
    have htsum_swap :
        (∑ m ∈ intBox n N,
          a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
            Complex.exp (z_m m)) =
        ∑' k : ℕ,
          ((2 * Real.pi * Complex.I) ^ k / (k.factorial : ℂ)) *
            ∑ idx : (Fin k → Fin n),
              (∏ s : Fin k, (((N : ℝ) * ΔVec r (idx s) : ℝ) : ℂ)) *
                gridPoly k idx (gridPt r) := by
      have hexp_m : ∀ m ∈ intBox n N,
          a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
            Complex.exp (z_m m) =
          ∑' k : ℕ,
            a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
              (z_m m ^ k / (k.factorial : ℂ)) := by
        intro m _
        rw [Complex.exp_eq_exp_ℂ, congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) (z_m m),
          tsum_mul_left]
      have hsumm_m : ∀ m ∈ intBox n N,
          Summable (fun k : ℕ =>
            a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
              (z_m m ^ k / (k.factorial : ℂ))) := by
        intro m _
        have hs := NormedSpace.expSeries_div_summable (𝔸 := ℂ) (z_m m)
        simpa [div_eq_mul_inv] using hs.mul_left
          (a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ))
      calc
        (∑ m ∈ intBox n N,
            a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
              Complex.exp (z_m m))
          = ∑ m ∈ intBox n N, ∑' k : ℕ,
              a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
                (z_m m ^ k / (k.factorial : ℂ)) :=
            Finset.sum_congr rfl hexp_m
        _ = ∑' k : ℕ, ∑ m ∈ intBox n N,
              a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
                (z_m m ^ k / (k.factorial : ℂ)) :=
            (Summable.tsum_finsetSum hsumm_m).symm
        _ = _ := by
          congr 1; ext k
          have hz_pow : ∀ m : Fin n → ℤ,
              z_m m ^ k = (2 * Real.pi * Complex.I) ^ k *
                ∑ idx : (Fin k → Fin n),
                  (∏ s : Fin k, (((m (idx s) : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
                    (∏ s : Fin k, (((N : ℝ) * ΔVec r (idx s) : ℝ) : ℂ)) := by
            intro m
            have hpull_2pi : z_m m = (2 * Real.pi * Complex.I) *
                ∑ j : Fin n,
                  (((m j : ℝ) / (N : ℝ) : ℝ) : ℂ) * (((N : ℝ) * ΔVec r j : ℝ) : ℂ) := by
              dsimp [z_m]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hpull_2pi, mul_pow, sum_fin_pow_eq_sum_pi]
            congr 1
            refine Finset.sum_congr rfl fun idx _ => Finset.prod_mul_distrib
          calc
            (∑ m ∈ intBox n N,
                a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
                  (z_m m ^ k / (k.factorial : ℂ)))
              = ((2 * Real.pi * Complex.I) ^ k / (k.factorial : ℂ)) *
                  ∑ m ∈ intBox n N, ∑ idx : (Fin k → Fin n),
                    (∏ s : Fin k, (((N : ℝ) * ΔVec r (idx s) : ℝ) : ℂ)) *
                      (coeffShift k idx m *
                        (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  rw [hz_pow m]
                  dsimp [coeffShift]
                  calc
                    a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ) *
                        ((2 * Real.pi * Complex.I) ^ k *
                          (∑ idx : Fin k → Fin n,
                            (∏ s : Fin k, (((m (idx s) : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
                              (∏ s : Fin k, (((N : ℝ) * ΔVec r (idx s) : ℝ) : ℂ))) /
                          (k.factorial : ℂ))
                      = ((2 * Real.pi * Complex.I) ^ k / (k.factorial : ℂ)) *
                          ((a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * ((gridPt r j).val : ℝ) / (L : ℝ)) : ℂ)) *
                            ∑ idx : Fin k → Fin n,
                              (∏ s : Fin k, (((m (idx s) : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
                                (∏ s : Fin k, (((N : ℝ) * ΔVec r (idx s) : ℝ) : ℂ))) := by ring
                    _ = _ := by
                        congr 1
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun idx _ => by ring
            _ = _ := by
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun idx _ => ?_
                rw [← Finset.mul_sum]
    rw [htsum_swap]
    -- Bound norm of the `k`-th term by `w k * Y_r k` where `Y_r k = (n^k)⁻¹ * ∑ idx, ‖gridPoly‖`
    let termC : ℕ → ℂ := fun k =>
      ((2 * Real.pi * Complex.I) ^ k / (k.factorial : ℂ)) *
        ∑ idx : (Fin k → Fin n),
          (∏ s : Fin k, (((N : ℝ) * ΔVec r (idx s) : ℝ) : ℂ)) *
            gridPoly k idx (gridPt r)
    let Y_r : ℕ → ℝ := fun k =>
      ((n : ℝ) ^ k)⁻¹ * ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm_norm : ∀ k : ℕ, ‖termC k‖ ≤ w k * Y_r k := by
      intro k
      dsimp [termC, w, Y_r]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have h2piI : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [h2piI]
      have hsum_le :
          ‖∑ idx : (Fin k → Fin n),
              (∏ s : Fin k, (((N : ℝ) * ΔVec r (idx s) : ℝ) : ℂ)) *
                gridPoly k idx (gridPt r)‖ ≤
            ((N : ℝ) / (2 * (L : ℝ))) ^ k *
              ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [norm_mul, norm_prod]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc
          (∏ s : Fin k, ‖(((N : ℝ) * ΔVec r (idx s) : ℝ) : ℂ)‖)
            ≤ ∏ _s : Fin k, ((N : ℝ) / (2 * (L : ℝ))) := by
              gcongr with s _
              rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hN_pos]
              have := mul_le_mul_of_nonneg_left (hΔ_le r (idx s)) hN_pos.le
              simpa [div_eq_mul_inv] using this
          _ = ((N : ℝ) / (2 * (L : ℝ))) ^ k := by simp [div_pow]
      calc
        (2 * Real.pi) ^ k / (k.factorial : ℝ) *
            ‖∑ idx : (Fin k → Fin n),
              (∏ s : Fin k, (((N : ℝ) * ΔVec r (idx s) : ℝ) : ℂ)) *
                gridPoly k idx (gridPt r)‖
          ≤ (2 * Real.pi) ^ k / (k.factorial : ℝ) *
              (((N : ℝ) / (2 * (L : ℝ))) ^ k *
                ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖) := by
            gcongr
        _ = ((n : ℝ) * ρ) ^ k / (k.factorial : ℝ) *
              (((n : ℝ) ^ k)⁻¹ * ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖) := by
            dsimp [ρ]
            have hn_pow_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_pos.ne'
            have hbase :
                (2 * Real.pi) ^ k * ((N : ℝ) / (2 * (L : ℝ))) ^ k * (n : ℝ) ^ k =
                  ((n : ℝ) * (Real.pi * (N : ℝ) / (L : ℝ))) ^ k := by
              rw [← mul_pow, ← mul_pow]
              congr 1
              field_simp [hL_ne]
            calc
              (2 * Real.pi) ^ k / (k.factorial : ℝ) *
                  (((N : ℝ) / (2 * (L : ℝ))) ^ k *
                    ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖)
                = ((2 * Real.pi) ^ k * ((N : ℝ) / (2 * (L : ℝ))) ^ k * (n : ℝ) ^ k) /
                    (k.factorial : ℝ) *
                    (((n : ℝ) ^ k)⁻¹ * ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖) := by
                  field_simp [hn_pow_ne]
              _ = _ := by rw [hbase]
    have hY_le : ∀ k : ℕ, Y_r k ≤ ∑ m ∈ intBox n N, ‖a m‖ := by
      intro k
      dsimp [Y_r]
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
      rw [inv_mul_le_iff₀ hn_pow_pos]
      calc
        (∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖)
          ≤ ∑ _idx : (Fin k → Fin n), (∑ m ∈ intBox n N, ‖a m‖) :=
            Finset.sum_le_sum fun idx _ => hgridPoly_bound k idx (gridPt r)
        _ = (n : ℝ) ^ k * ∑ m ∈ intBox n N, ‖a m‖ := by
            simp
    have hY_nn : ∀ k, 0 ≤ Y_r k := fun k => by
      dsimp [Y_r]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hn_pos.le k))
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hwY2_sum : Summable (fun k => w k * Y_r k ^ 2) := by
      refine Summable.of_nonneg_of_le
        (fun k => mul_nonneg (hw_nn k) (sq_nonneg _))
        (fun k => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hY_nn k) (hY_le k) 2) (hw_nn k))
        (hw_sum.mul_right _)
    obtain ⟨hwY_sum, hcs_tsum⟩ := tsum_mul_sq_le_tsum_mul_tsum_sq hw_nn hY_nn hw_sum hwY2_sum
    have htermC_sum : Summable termC := hwY_sum.of_norm_bounded hterm_norm
    have hnorm_tsum : ‖∑' k, termC k‖ ≤ ∑' k, w k * Y_r k :=
      (norm_tsum_le_tsum_norm htermC_sum.norm).trans
        (htermC_sum.norm.tsum_le_tsum hterm_norm hwY_sum)
    have hY2_cs : ∀ k : ℕ,
        w k * Y_r k ^ 2 ≤
          (ρ ^ k / (k.factorial : ℝ)) *
            ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2 := by
      intro k
      have hcard_idx : ((Finset.univ : Finset (Fin k → Fin n)).card : ℝ) = (n : ℝ) ^ k := by
        simp
      have hfin_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → Fin n))
        (fun _ => (1 : ℝ)) (fun idx => ‖gridPoly k idx (gridPt r)‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_idx] at hfin_cs
      dsimp [w, Y_r]
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
      rw [mul_pow, mul_pow]
      calc
        (n : ℝ) ^ k * ρ ^ k / (k.factorial : ℝ) *
            (((n : ℝ) ^ k)⁻¹ ^ 2 * (∑ idx : Fin k → Fin n, ‖gridPoly k idx (gridPt r)‖) ^ 2)
          ≤ (n : ℝ) ^ k * ρ ^ k / (k.factorial : ℝ) *
              (((n : ℝ) ^ k)⁻¹ ^ 2 * ((n : ℝ) ^ k *
                ∑ idx : Fin k → Fin n, ‖gridPoly k idx (gridPt r)‖ ^ 2)) := by
            gcongr
        _ = (ρ ^ k / (k.factorial : ℝ)) *
              ∑ idx : Fin k → Fin n, ‖gridPoly k idx (gridPt r)‖ ^ 2 := by
            field_simp [hn_pow_pos.ne']
    have hmajor_sum :
        Summable (fun k : ℕ =>
          (ρ ^ k / (k.factorial : ℝ)) *
            ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2) := by
      refine Summable.of_nonneg_of_le
        (fun k => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (fun k => ?_) (hw_sum.mul_right ((∑ m ∈ intBox n N, ‖a m‖) ^ 2))
      dsimp [w]
      rw [mul_pow]
      have hidx_sum :
          (∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2) ≤
            (n : ℝ) ^ k * (∑ m ∈ intBox n N, ‖a m‖) ^ 2 := by
        calc
          (∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2)
            ≤ ∑ _idx : (Fin k → Fin n), (∑ m ∈ intBox n N, ‖a m‖) ^ 2 :=
              Finset.sum_le_sum fun idx _ =>
                pow_le_pow_left₀ (norm_nonneg _) (hgridPoly_bound k idx (gridPt r)) 2
          _ = (n : ℝ) ^ k * (∑ m ∈ intBox n N, ‖a m‖) ^ 2 := by simp
      calc
        (ρ ^ k / (k.factorial : ℝ)) *
            ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2
          ≤ (ρ ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ k * (∑ m ∈ intBox n N, ‖a m‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hidx_sum (by positivity)
        _ = (n : ℝ) ^ k * ρ ^ k / (k.factorial : ℝ) * (∑ m ∈ intBox n N, ‖a m‖) ^ 2 := by ring
    calc
      ‖∑' k, termC k‖ ^ 2
        ≤ (∑' k, w k * Y_r k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_tsum 2
      _ ≤ (∑' k, w k) * (∑' k, w k * Y_r k ^ 2) := hcs_tsum
      _ ≤ 2 * (∑' k, (ρ ^ k / (k.factorial : ℝ)) *
            ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2) :=
          mul_le_mul hw_tsum_le2 (hwY2_sum.tsum_le_tsum hY2_cs hmajor_sum)
            (tsum_nonneg fun k => mul_nonneg (hw_nn k) (sq_nonneg _)) (by norm_num)
  -- Sum `hpointwise` over `r ∈ R`, inject `R` into `Fin n → Fin L`, and apply `discrete_grid_parseval`!
  have hsumm_r : ∀ r ∈ R,
      Summable (fun k : ℕ =>
        (ρ ^ k / (k.factorial : ℝ)) *
          ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2) := by
    intro r _
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (fun k => ?_) (hw_sum.mul_right ((∑ m ∈ intBox n N, ‖a m‖) ^ 2))
    dsimp [w]
    rw [mul_pow]
    have hidx_sum :
        (∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2) ≤
          (n : ℝ) ^ k * (∑ m ∈ intBox n N, ‖a m‖) ^ 2 := by
      calc
        (∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2)
          ≤ ∑ _idx : (Fin k → Fin n), (∑ m ∈ intBox n N, ‖a m‖) ^ 2 :=
            Finset.sum_le_sum fun idx _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hgridPoly_bound k idx (gridPt r)) 2
        _ = (n : ℝ) ^ k * (∑ m ∈ intBox n N, ‖a m‖) ^ 2 := by simp
    calc
      (ρ ^ k / (k.factorial : ℝ)) *
          ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2
        ≤ (ρ ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ k * (∑ m ∈ intBox n N, ‖a m‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hidx_sum (by positivity)
      _ = (n : ℝ) ^ k * ρ ^ k / (k.factorial : ℝ) * (∑ m ∈ intBox n N, ‖a m‖) ^ 2 := by ring
  have hk_grid_le : ∀ k : ℕ,
      (ρ ^ k / (k.factorial : ℝ)) *
        ∑ r ∈ R, ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2 ≤
      w k * (((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖a m‖ ^ 2) := by
    intro k
    rw [Finset.sum_comm]
    have hidx_parseval : ∀ idx : (Fin k → Fin n),
        (∑ r ∈ R, ‖gridPoly k idx (gridPt r)‖ ^ 2) ≤
          ((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖a m‖ ^ 2 := by
      intro idx
      have hinj_sum :
          (∑ r ∈ R, ‖gridPoly k idx (gridPt r)‖ ^ 2) =
            ∑ g ∈ R.image gridPt, ‖gridPoly k idx g‖ ^ 2 :=
        (Finset.sum_image (f := fun g => ‖gridPoly k idx g‖ ^ 2) hgrid_inj).symm
      rw [hinj_sum]
      calc
        (∑ g ∈ R.image gridPt, ‖gridPoly k idx g‖ ^ 2)
          ≤ ∑ g : (Fin n → Fin L), ‖gridPoly k idx g‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = ((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖coeffShift k idx m‖ ^ 2 :=
            discrete_grid_parseval h2NL (coeffShift k idx)
        _ ≤ ((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖a m‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) (by positivity)
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            dsimp [coeffShift]
            rw [norm_mul, norm_prod]
            have hprod1 : (∏ s : Fin k, ‖(((m (idx s) : ℝ) / (N : ℝ) : ℝ) : ℂ)‖) ≤ 1 := by
              calc
                (∏ s : Fin k, ‖(((m (idx s) : ℝ) / (N : ℝ) : ℝ) : ℂ)‖)
                  ≤ ∏ _s : Fin k, (1 : ℝ) := by
                    gcongr with s _
                    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos,
                      div_le_one hN_pos]
                    have hm_box := mem_intBox_iff.mp hm (idx s)
                    rw [abs_le]
                    exact ⟨by exact_mod_cast hm_box.1, by exact_mod_cast hm_box.2⟩
                _ = 1 := by simp
            exact mul_le_of_le_one_right (norm_nonneg _) hprod1
    calc
      (ρ ^ k / (k.factorial : ℝ)) *
          ∑ idx : (Fin k → Fin n), ∑ r ∈ R, ‖gridPoly k idx (gridPt r)‖ ^ 2
        ≤ (ρ ^ k / (k.factorial : ℝ)) *
            ∑ _idx : (Fin k → Fin n), (((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖a m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ => hidx_parseval idx) (by positivity)
      _ = w k * (((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖a m‖ ^ 2) := by
          dsimp [w]
          simp [mul_pow]
          ring
  have hsum_r_summable :
      Summable (fun k : ℕ =>
        (ρ ^ k / (k.factorial : ℝ)) *
          ∑ r ∈ R, ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2) := by
    have hs := summable_sum hsumm_r
    simpa [Finset.mul_sum] using hs
  calc
    (∑ r ∈ R,
        ‖∑ m ∈ intBox n N, a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t r j) : ℂ)‖ ^ 2)
      ≤ ∑ r ∈ R, 2 * ∑' k : ℕ, (ρ ^ k / (k.factorial : ℝ)) *
          ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2 :=
        Finset.sum_le_sum hpointwise
    _ = 2 * ∑' k : ℕ, (ρ ^ k / (k.factorial : ℝ)) *
          ∑ r ∈ R, ∑ idx : (Fin k → Fin n), ‖gridPoly k idx (gridPt r)‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hsumm_r]
        exact congrArg (2 * ·) (tsum_congr fun k => (Finset.mul_sum _ _ _).symm)
    _ ≤ 2 * ∑' k : ℕ, w k * (((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖a m‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (hsum_r_summable.tsum_le_tsum hk_grid_le (hw_sum.mul_right _))
          (by norm_num)
    _ = 2 * (∑' k, w k) * ((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖a m‖ ^ 2 := by
        rw [tsum_mul_right]; ring
    _ ≤ 4 * ((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖a m‖ ^ 2 := by
        have h1 : 2 * (∑' k, w k) ≤ 4 := by linarith
        have h2 : 0 ≤ ((L : ℝ) ^ n) * ∑ m ∈ intBox n N, ‖a m‖ ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        nlinarith

/-! ## Section 2: `Fin n`-Indexed Integral Basis and Dirichlet Unit-Lattice Balancing -/

/-- Canonical `ℤ`-basis of `𝓞 K` indexed by `Fin (Module.finrank ℚ K)`. -/
noncomputable def intBasisFin (K : Type*) [Field K] [NumberField K] :
    Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex <|
    Fintype.equivFinOfCardEq <| by
      rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank]

/-- Adjugate Cramer formula reconstructing integer coordinates `(intBasisFin K).repr y` from
traces `Algebra.trace ℤ (𝓞 K) (y * intBasisFin K j)`. -/
lemma discr_mul_intBasisFin_repr {K : Type*} [Field K] [NumberField K]
    (y : 𝓞 K) (i : Fin (Module.finrank ℚ K)) :
    NumberField.discr K * (intBasisFin K).repr y i =
      ∑ j : Fin (Module.finrank ℚ K),
        (Algebra.traceMatrix ℤ (intBasisFin K)).adjugate i j *
          Algebra.trace ℤ (𝓞 K) (y * intBasisFin K j) := by
  let b := intBasisFin K
  let M := Algebra.traceMatrix ℤ b
  have hdet : M.det = NumberField.discr K := by
    rw [← NumberField.discr_eq_discr K b, Algebra.discr_def]
  have hMc : M *ᵥ (fun k => b.repr y k) = fun j => Algebra.trace ℤ (𝓞 K) (y * b j) := by
    ext j
    simp only [M, Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    conv_rhs => rw [← b.sum_repr y]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul_of_tower, smul_eq_mul, mul_comm (b j),
      mul_comm (b.repr y k)]
  have hadj := congrArg (M.adjugate *ᵥ ·) hMc
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hadj
  have hi := congrFun hadj i
  simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using hi

/-- Dual-trace element construction: for any vector `L : Fin (Module.finrank ℚ K) → ℤ`, the
algebraic integer `ξ = ∑ k, (M.adjugate *ᵥ L) k • b k ∈ 𝓞 K` satisfies
`Algebra.trace ℤ (𝓞 K) (ξ * y) = NumberField.discr K * ∑ j, b.repr y j * L j` for all `y ∈ 𝓞 K`,
is nonzero whenever `L ≠ 0`, and has complex embeddings bounded linearly in `‖L‖_∞`. -/
lemma exists_dual_trace_element (K : Type*) [Field K] [NumberField K] :
    ∃ C_dual : ℝ, 1 ≤ C_dual ∧
      ∀ L : Fin (Module.finrank ℚ K) → ℤ,
        ∃ ξ : 𝓞 K,
          (L ≠ 0 → ξ ≠ 0) ∧
          (∀ y : 𝓞 K,
            Algebra.trace ℤ (𝓞 K) (ξ * y) =
              NumberField.discr K * ∑ j, (intBasisFin K).repr y j * L j) ∧
          (∀ B : ℝ, 0 ≤ B → (∀ j, |(L j : ℝ)| ≤ B) →
            ∀ φ : (K →+* ℂ), ‖φ (ξ : K)‖ ≤ C_dual * B) := by
  let n := Module.finrank ℚ K
  let b := intBasisFin K
  let M := Algebra.traceMatrix ℤ b
  have hdet : M.det = NumberField.discr K := by
    rw [← NumberField.discr_eq_discr K b, Algebra.discr_def]
  have hdiscr_ne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  let C_dual : ℝ :=
    1 + ∑ k : Fin n, (∑ j : Fin n, |(M.adjugate k j : ℝ)|) *
      (1 + ∑ ψ : (K →+* ℂ), ‖ψ (b k : K)‖)
  refine ⟨C_dual, ?_, fun L => ?_⟩
  · have hnn : 0 ≤ ∑ k : Fin n, (∑ j : Fin n, |(M.adjugate k j : ℝ)|) *
        (1 + ∑ ψ : (K →+* ℂ), ‖ψ (b k : K)‖) :=
      Finset.sum_nonneg fun k _ => mul_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    dsimp [C_dual]; linarith
  · let c : Fin n → ℤ := M.adjugate *ᵥ L
    let ξ : 𝓞 K := ∑ k : Fin n, c k • b k
    have htr_basis : ∀ j : Fin n, Algebra.trace ℤ (𝓞 K) (ξ * b j) = NumberField.discr K * L j := by
      intro j
      have hsum : ξ * b j = ∑ k : Fin n, c k • (b k * b j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => smul_mul_assoc (c k) (b k) (b j)
      rw [hsum, map_sum]
      have hMc : (∑ k : Fin n, Algebra.trace ℤ (𝓞 K) (c k • (b k * b j))) = (M *ᵥ c) j := by
        simp only [M, Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply,
          Algebra.traceForm_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.map_smul_of_tower, smul_eq_mul, mul_comm (c k), mul_comm (b j)]
      rw [hMc]
      have hmul : M *ᵥ c = (NumberField.discr K) • L := by
        dsimp [c]
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdet, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hmul]
      simp
    refine ⟨ξ, ?_, ?_, ?_⟩
    · intro hL_ne hξ0
      apply hL_ne
      ext j
      have h0 : Algebra.trace ℤ (𝓞 K) (ξ * b j) = 0 := by simp [hξ0]
      rw [htr_basis j] at h0
      exact (mul_eq_zero.mp h0).resolve_left hdiscr_ne
    · intro y
      conv_lhs => rw [← b.sum_repr y]
      rw [Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, LinearMap.map_smul_of_tower, smul_eq_mul, htr_basis j]
      ring
    · intro B hB hLB φ
      have hφ_ξ : φ (ξ : K) = ∑ k : Fin n, (c k : ℂ) * φ (b k : K) := by
        have hcoe : (ξ : K) = ∑ k : Fin n, (c k : K) * (b k : K) := by
          simp [ξ, RingOfIntegers.coe_eq_algebraMap]
        rw [hcoe, map_sum]
        refine Finset.sum_congr rfl fun k _ => by simp
      rw [hφ_ξ]
      have hc_bound : ∀ k : Fin n, |(c k : ℝ)| ≤ (∑ j : Fin n, |(M.adjugate k j : ℝ)|) * B := by
        intro k
        have hck : (c k : ℝ) = ∑ j : Fin n, (M.adjugate k j : ℝ) * (L j : ℝ) := by
          dsimp [c, Matrix.mulVec, dotProduct]
          push_cast; rfl
        rw [hck, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hLB j) (abs_nonneg _)
      calc
        ‖∑ k : Fin n, (c k : ℂ) * φ (b k : K)‖
          ≤ ∑ k : Fin n, ‖(c k : ℂ) * φ (b k : K)‖ := norm_sum_le _ _
        _ = ∑ k : Fin n, |(c k : ℝ)| * ‖φ (b k : K)‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ k : Fin n, ((∑ j : Fin n, |(M.adjugate k j : ℝ)|) * B) *
              (1 + ∑ ψ : (K →+* ℂ), ‖ψ (b k : K)‖) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hφ_le : ‖φ (b k : K)‖ ≤ 1 + ∑ ψ : (K →+* ℂ), ‖ψ (b k : K)‖ := by
              have hmem : ‖φ (b k : K)‖ ≤ ∑ ψ : (K →+* ℂ), ‖ψ (b k : K)‖ :=
                Finset.single_le_sum (fun ψ _ => norm_nonneg (ψ (b k : K))) (Finset.mem_univ φ)
              linarith
            exact mul_le_mul (hc_bound k) hφ_le (norm_nonneg _)
              (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB)
        _ ≤ C_dual * B := by
            dsimp [C_dual]
            have hrewrite :
                (∑ k : Fin n, ((∑ j : Fin n, |(M.adjugate k j : ℝ)|) * B) *
                  (1 + ∑ ψ : (K →+* ℂ), ‖ψ (b k : K)‖)) =
                (∑ k : Fin n, (∑ j : Fin n, |(M.adjugate k j : ℝ)|) *
                  (1 + ∑ ψ : (K →+* ℂ), ‖ψ (b k : K)‖)) * B := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
            rw [hrewrite]
            linarith

/-- **Dirichlet Unit-Lattice Generator Balancing**:
for every algebraic number field `K`, there exists a constant `C_bal ≥ 1` such that every nonzero
`β₀ ∈ 𝓞 K` has an associate `u * β₀` (`u : (𝓞 K)ˣ`) whose `intBasisFin K` coordinates satisfy
`|((intBasisFin K).repr (u * β₀) i : ℝ)| ≤ C_bal * (Ideal.absNorm (Ideal.span {β₀}) : ℝ) ^ (1 / n)`. -/
theorem exists_unit_balanced_generator (K : Type*) [Field K] [NumberField K] :
    ∃ C_bal : ℝ, 1 ≤ C_bal ∧
      ∀ β₀ : 𝓞 K, β₀ ≠ 0 →
        ∃ u : (𝓞 K)ˣ, ∀ i : Fin (Module.finrank ℚ K),
          |((intBasisFin K).repr ((u : 𝓞 K) * β₀) i : ℝ)| ≤
            C_bal * ((Ideal.absNorm (Ideal.span ({β₀} : Set (𝓞 K))) : ℝ) ^
              (1 / (Module.finrank ℚ K : ℝ))) := by
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : 0 < n := Module.finrank_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let L_unit := NumberField.Units.unitLattice K
  let bZ := NumberField.Units.basisUnitLattice K
  let bU := bZ.ofZLatticeBasis ℝ L_unit
  let R₀ : ℝ := ∑ idx, ‖bU idx‖
  have hR₀_nn : 0 ≤ R₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let M_exp : ℝ := Real.exp (((Fintype.card (InfinitePlace K) : ℝ) + 1) * R₀)
  let b := intBasisFin K
  let M_tr := Algebra.traceMatrix ℤ b
  let C_tr : ℝ :=
    ∑ i : Fin n, ∑ j : Fin n,
      |(M_tr.adjugate i j : ℝ)| * (1 + ∑ φ : (K →+* ℂ), ‖φ (b j : K)‖)
  let C_bal : ℝ := 1 + C_tr * M_exp
  have hC_bal_ge1 : 1 ≤ C_bal := by
    have hCtr_nn : 0 ≤ C_tr :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (abs_nonneg _)
          (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    have hM_pos : 0 < M_exp := Real.exp_pos _
    dsimp [C_bal]
    nlinarith
  refine ⟨C_bal, hC_bal_ge1, fun β₀ hβ₀ => ?_⟩
  let N₀ : ℕ := Ideal.absNorm (Ideal.span ({β₀} : Set (𝓞 K)))
  have hβ₀K : (β₀ : K) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).mpr hβ₀
  have hN₀_eq : (N₀ : ℝ) = |(Algebra.norm ℚ (β₀ : K) : ℝ)| := by
    have h1 : ((N₀ : ℕ) : ℤ) = |Algebra.norm ℤ β₀| := by
      rw [show N₀ = (Algebra.norm ℤ β₀).natAbs from Ideal.absNorm_span_singleton β₀,
        Int.natCast_natAbs]
    have h2 : ((N₀ : ℕ) : ℚ) = |(Algebra.norm ℤ β₀ : ℚ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast h1
    rw [Algebra.coe_norm_int β₀] at h2
    have h3 : ((N₀ : ℕ) : ℝ) = ((|Algebra.norm ℚ (β₀ : K)| : ℚ) : ℝ) := by
      exact_mod_cast h2
    simpa only [Rat.cast_abs] using h3
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by
    rw [hN₀_eq]
    have hne : Algebra.norm ℚ (β₀ : K) ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hβ₀K
    exact_mod_cast abs_pos.mpr hne
  let y : NumberField.Units.dirichletUnitTheorem.logSpace K := fun w =>
    (mult w.val : ℝ) * (Real.log (w.val (β₀ : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ))
  -- Round `y` in `bU`
  let z_sub : L_unit := ∑ idx, ⌊bU.repr y idx⌋ • bZ idx
  rcases z_sub.property with ⟨u_add, -, hu_add⟩
  let u : (𝓞 K)ˣ := (Additive.toMul u_add)⁻¹
  have hlog_u :
      NumberField.Units.logEmbedding K (Additive.ofMul u) = -(z_sub : NumberField.Units.dirichletUnitTheorem.logSpace K) := by
    have : Additive.ofMul u = -u_add := by rfl
    rw [this, map_neg]
    exact neg_inj.mpr hu_add
  have hy_shift_norm :
      ‖y + NumberField.Units.logEmbedding K (Additive.ofMul u)‖ ≤ R₀ := by
    rw [hlog_u, ← sub_eq_add_neg]
    have hdecomp : y - (z_sub : NumberField.Units.dirichletUnitTheorem.logSpace K) =
        ∑ idx, (bU.repr y idx - (⌊bU.repr y idx⌋ : ℝ)) • bU idx := by
      conv_lhs => rw [← bU.sum_repr y]
      have hz_coe : (z_sub : NumberField.Units.dirichletUnitTheorem.logSpace K) =
          ∑ idx, (⌊bU.repr y idx⌋ : ℝ) • bU idx := by
        simp only [z_sub, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hbU_eq : bU idx = (bZ idx : NumberField.Units.dirichletUnitTheorem.logSpace K) :=
          bZ.ofZLatticeBasis_apply ℝ L_unit idx
        rw [hbU_eq, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ]
      rw [hz_coe, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun idx _ => (sub_smul _ _ _).symm
    rw [hdecomp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hfract1 : 0 ≤ bU.repr y idx - (⌊bU.repr y idx⌋ : ℝ) :=
      sub_nonneg.mpr (Int.floor_le _)
    have hfract2 : bU.repr y idx - (⌊bU.repr y idx⌋ : ℝ) ≤ 1 := by
      linarith [Int.lt_floor_add_one (bU.repr y idx)]
    have habs_le1 : |bU.repr y idx - (⌊bU.repr y idx⌋ : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, hfract2⟩
    exact mul_le_of_le_one_left (norm_nonneg _) habs_le1
  let β : 𝓞 K := (u : 𝓞 K) * β₀
  have hβK : (β : K) = (u : K) * (β₀ : K) := by
    simp [β, RingOfIntegers.coe_eq_algebraMap]
  have huK_ne : (u : K) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).mpr u.ne_zero
  have hβK_ne : (β : K) ≠ 0 := by rw [hβK]; exact mul_ne_zero huK_ne hβ₀K
  have hNβ_eq : |(Algebra.norm ℚ (β : K) : ℝ)| = (N₀ : ℝ) := by
    rw [hN₀_eq, hβK, map_mul]
    have hu_norm : |(Algebra.norm ℚ (u : K) : ℝ)| = 1 := by
      have h1 : |Algebra.norm ℤ (u : 𝓞 K)| = 1 :=
        Int.isUnit_iff_abs_eq.mp (u.isUnit.map (Algebra.norm ℤ))
      have h2 : |(Algebra.norm ℤ (u : 𝓞 K) : ℚ)| = 1 := by
        rw [← Int.cast_abs]
        exact_mod_cast h1
      rw [Algebra.coe_norm_int (u : 𝓞 K)] at h2
      have h3 : ((|Algebra.norm ℚ (u : K)| : ℚ) : ℝ) = 1 := by
        exact_mod_cast h2
      simpa only [Rat.cast_abs] using h3
    push_cast
    rw [abs_mul, hu_norm, one_mul]
  -- Bound `|Real.log (w (β : K)) - (1 / n) * Real.log N₀|` at all infinite places `w`
  let w₀ : InfinitePlace K := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
  have hplace_not_w₀ : ∀ (w : InfinitePlace K) (hw : w ≠ w₀),
      |(mult w : ℝ) * (Real.log (w (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ))| ≤ R₀ := by
    intro w hw
    have hcomp :
        (y + NumberField.Units.logEmbedding K (Additive.ofMul u)) ⟨w, hw⟩ =
          (mult w : ℝ) * (Real.log (w (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ)) := by
      simp only [Pi.add_apply, y, NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
      have hw_mul : w (β : K) = w (u : K) * w (β₀ : K) := by rw [hβK, map_mul]
      have hw_u_pos : 0 < w (u : K) := InfinitePlace.pos_iff.mpr huK_ne
      have hw_β₀_pos : 0 < w (β₀ : K) := InfinitePlace.pos_iff.mpr hβ₀K
      rw [hw_mul, Real.log_mul hw_u_pos.ne' hw_β₀_pos.ne']
      ring
    rw [← hcomp, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (y + NumberField.Units.logEmbedding K (Additive.ofMul u)) ⟨w, hw⟩).trans
      hy_shift_norm
  have hsum_zero :
      ∑ w : InfinitePlace K,
        (mult w : ℝ) * (Real.log (w (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ)) = 0 := by
    have hprod_β := InfinitePlace.prod_eq_abs_norm (β : K)
    have hprod_pos : ∀ w : InfinitePlace K, 0 < w (β : K) ^ mult w := fun w =>
      pow_pos (InfinitePlace.pos_iff.mpr hβK_ne) _
    have hlog_prod :
        Real.log (∏ w : InfinitePlace K, w (β : K) ^ mult w) =
          ∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w (β : K)) := by
      rw [Real.log_prod (fun w _ => (hprod_pos w).ne')]
      refine Finset.sum_congr rfl fun w _ => Real.log_pow _ _
    have hcast_norm : ((|Algebra.norm ℚ (β : K)| : ℚ) : ℝ) = (N₀ : ℝ) := by
      simpa only [Rat.cast_abs] using hNβ_eq
    rw [hcast_norm] at hprod_β
    have hsum_mult : (∑ w : InfinitePlace K, (mult w : ℝ)) = (n : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
    calc
      (∑ w : InfinitePlace K,
          (mult w : ℝ) * (Real.log (w (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ)))
        = (∑ w : InfinitePlace K, (mult w : ℝ) * Real.log (w (β : K))) -
            (∑ w : InfinitePlace K, (mult w : ℝ)) * ((1 / (n : ℝ)) * Real.log (N₀ : ℝ)) := by
          rw [Finset.sum_mul]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => by ring
      _ = Real.log (N₀ : ℝ) - (n : ℝ) * ((1 / (n : ℝ)) * Real.log (N₀ : ℝ)) := by
          rw [← hlog_prod, hprod_β, hsum_mult]
      _ = 0 := by field_simp [hnR_pos.ne']; ring
  have hplace_all : ∀ w : InfinitePlace K,
      |Real.log (w (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ)| ≤
        ((Fintype.card (InfinitePlace K) : ℝ) + 1) * R₀ := by
    intro w
    have hmult_ge1 : (1 : ℝ) ≤ (mult w : ℝ) := by
      have : 1 ≤ mult w := by rw [InfinitePlace.mult]; split_ifs <;> omega
      exact_mod_cast this
    suffices hmult_bound :
        |(mult w : ℝ) * (Real.log (w (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ))| ≤
          ((Fintype.card (InfinitePlace K) : ℝ) + 1) * R₀ by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le zero_lt_one hmult_ge1)] at hmult_bound
      calc
        |Real.log (w (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ)|
          ≤ (mult w : ℝ) * |Real.log (w (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ)| :=
            le_mul_of_one_le_left (abs_nonneg _) hmult_ge1
        _ ≤ ((Fintype.card (InfinitePlace K) : ℝ) + 1) * R₀ := hmult_bound
    by_cases hw : w = w₀
    · rw [hw]
      have hsplit := Fintype.sum_eq_add_sum_subtype_ne
        (fun v : InfinitePlace K =>
          (mult v : ℝ) * (Real.log (v (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ))) w₀
      rw [hsum_zero] at hsplit
      have hw0_eq :
          (mult w₀ : ℝ) * (Real.log (w₀ (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ)) =
            - ∑ v : {v : InfinitePlace K // v ≠ w₀},
                (mult v.val : ℝ) * (Real.log (v.val (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ)) := by
        linarith
      rw [hw0_eq, abs_neg]
      calc
        |∑ v : {v : InfinitePlace K // v ≠ w₀},
            (mult v.val : ℝ) * (Real.log (v.val (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ))|
          ≤ ∑ v : {v : InfinitePlace K // v ≠ w₀},
              |(mult v.val : ℝ) * (Real.log (v.val (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v : {v : InfinitePlace K // v ≠ w₀}, R₀ :=
            Finset.sum_le_sum fun v _ => hplace_not_w₀ v.val v.property
        _ = (Fintype.card {v : InfinitePlace K // v ≠ w₀} : ℝ) * R₀ := by simp
        _ ≤ ((Fintype.card (InfinitePlace K) : ℝ) + 1) * R₀ := by
            have hcard_le : (Fintype.card {v : InfinitePlace K // v ≠ w₀} : ℝ) ≤
                (Fintype.card (InfinitePlace K) : ℝ) + 1 := by
              have : Fintype.card {v : InfinitePlace K // v ≠ w₀} ≤ Fintype.card (InfinitePlace K) :=
                Fintype.card_subtype_le _
              exact_mod_cast this.trans (Nat.le_succ _)
            exact mul_le_mul_of_nonneg_right hcard_le hR₀_nn
    · calc
        |(mult w : ℝ) * (Real.log (w (β : K)) - (1 / (n : ℝ)) * Real.log (N₀ : ℝ))|
          ≤ R₀ := hplace_not_w₀ w hw
        _ = 1 * R₀ := (one_mul R₀).symm
        _ ≤ ((Fintype.card (InfinitePlace K) : ℝ) + 1) * R₀ :=
            mul_le_mul_of_nonneg_right
              (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (InfinitePlace K))]) hR₀_nn
  have hemb_bound : ∀ φ : (K →+* ℂ),
      ‖φ (β : K)‖ ≤ M_exp * (N₀ : ℝ) ^ (1 / (n : ℝ)) := by
    intro φ
    let w : InfinitePlace K := InfinitePlace.mk φ
    have hw_val : w (β : K) = ‖φ (β : K)‖ := InfinitePlace.apply φ (β : K)
    have hw_pos : 0 < w (β : K) := InfinitePlace.pos_iff.mpr hβK_ne
    have hlog_le : Real.log (w (β : K)) ≤
        ((Fintype.card (InfinitePlace K) : ℝ) + 1) * R₀ + (1 / (n : ℝ)) * Real.log (N₀ : ℝ) := by
      have := (abs_le.mp (hplace_all w)).2
      linarith
    have hexp_le := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log hw_pos, Real.exp_add, mul_comm (1 / (n : ℝ)), ← Real.rpow_def_of_pos hN₀_pos]
      at hexp_le
    rwa [← hw_val]
  refine ⟨u, fun i => ?_⟩
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
    exact_mod_cast h1
  have hdiscr_repr := congrArg (Int.cast : ℤ → ℝ) (discr_mul_intBasisFin_repr β i)
  push_cast at hdiscr_repr
  have habs_repr :
      |(b.repr β i : ℝ)| ≤
        ∑ j : Fin n, |(M_tr.adjugate i j : ℝ)| * |(Algebra.trace ℤ (𝓞 K) (β * b j) : ℝ)| := by
    calc
      |(b.repr β i : ℝ)|
        ≤ |(NumberField.discr K : ℝ)| * |(b.repr β i : ℝ)| :=
          le_mul_of_one_le_left (abs_nonneg _) hdiscr_ge1
      _ = |(NumberField.discr K : ℝ) * (b.repr β i : ℝ)| := (abs_mul _ _).symm
      _ = |∑ j : Fin n, (M_tr.adjugate i j : ℝ) * (Algebra.trace ℤ (𝓞 K) (β * b j) : ℝ)| := by
          rw [hdiscr_repr]
      _ ≤ ∑ j : Fin n, |(M_tr.adjugate i j : ℝ)| * |(Algebra.trace ℤ (𝓞 K) (β * b j) : ℝ)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
  have htr_bound : ∀ j : Fin n,
      |(Algebra.trace ℤ (𝓞 K) (β * b j) : ℝ)| ≤
        (1 + ∑ φ : (K →+* ℂ), ‖φ (b j : K)‖) * (M_exp * (N₀ : ℝ) ^ (1 / (n : ℝ))) := by
    intro j
    have htrC : ((Algebra.trace ℤ (𝓞 K) (β * b j) : ℝ) : ℂ) =
        ∑ φ : (K →+* ℂ), φ (β : K) * φ (b j : K) := by
      have hQ : (Algebra.trace ℤ (𝓞 K) (β * b j) : ℚ) = Algebra.trace ℚ K ((β * b j : 𝓞 K) : K) :=
        Algebra.coe_trace_int (β * b j)
      have hC := trace_eq_sum_embeddings ℂ (K := ℚ) (L := K) (x := ((β * b j : 𝓞 K) : K))
      let hEquiv : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ) :=
        { toFun := AlgHom.toRingHom
          invFun := fun f => f.toRatAlgHom
          left_inv := fun f => by ext; rfl
          right_inv := fun f => by ext; rfl }
      calc
        ((Algebra.trace ℤ (𝓞 K) (β * b j) : ℝ) : ℂ)
          = algebraMap ℚ ℂ (Algebra.trace ℚ K ((β * b j : 𝓞 K) : K)) := by
            rw [← hQ]; simp
        _ = ∑ σ : (K →ₐ[ℚ] ℂ), σ ((β * b j : 𝓞 K) : K) := hC
        _ = ∑ φ : (K →+* ℂ), φ ((β * b j : 𝓞 K) : K) :=
            Equiv.sum_comp hEquiv (fun φ : (K →+* ℂ) => φ ((β * b j : 𝓞 K) : K))
        _ = ∑ φ : (K →+* ℂ), φ (β : K) * φ (b j : K) := by
            refine Finset.sum_congr rfl fun φ _ => ?_
            simp [RingOfIntegers.coe_eq_algebraMap]
    have hnormC : |(Algebra.trace ℤ (𝓞 K) (β * b j) : ℝ)| =
        ‖∑ φ : (K →+* ℂ), φ (β : K) * φ (b j : K)‖ := by
      rw [← htrC, Complex.norm_real, Real.norm_eq_abs]
    rw [hnormC]
    calc
      ‖∑ φ : (K →+* ℂ), φ (β : K) * φ (b j : K)‖
        ≤ ∑ φ : (K →+* ℂ), ‖φ (β : K) * φ (b j : K)‖ := norm_sum_le _ _
      _ ≤ ∑ φ : (K →+* ℂ), (M_exp * (N₀ : ℝ) ^ (1 / (n : ℝ))) * ‖φ (b j : K)‖ := by
          refine Finset.sum_le_sum fun φ _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hemb_bound φ) (norm_nonneg _)
      _ = (∑ φ : (K →+* ℂ), ‖φ (b j : K)‖) * (M_exp * (N₀ : ℝ) ^ (1 / (n : ℝ))) := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ (1 + ∑ φ : (K →+* ℂ), ‖φ (b j : K)‖) * (M_exp * (N₀ : ℝ) ^ (1 / (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hN₀_pos.le _)
  calc
    |(b.repr β i : ℝ)|
      ≤ ∑ j : Fin n, |(M_tr.adjugate i j : ℝ)| * |(Algebra.trace ℤ (𝓞 K) (β * b j) : ℝ)| :=
        habs_repr
    _ ≤ ∑ j : Fin n, |(M_tr.adjugate i j : ℝ)| *
          ((1 + ∑ φ : (K →+* ℂ), ‖φ (b j : K)‖) * (M_exp * (N₀ : ℝ) ^ (1 / (n : ℝ)))) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (htr_bound j) (abs_nonneg _)
    _ ≤ C_tr * (M_exp * (N₀ : ℝ) ^ (1 / (n : ℝ))) := by
        have hrow_le :
            (∑ j : Fin n, |(M_tr.adjugate i j : ℝ)| * (1 + ∑ φ : (K →+* ℂ), ‖φ (b j : K)‖)) ≤ C_tr :=
          Finset.single_le_sum
            (f := fun i' : Fin n =>
              ∑ j : Fin n, |(M_tr.adjugate i' j : ℝ)| * (1 + ∑ φ : (K →+* ℂ), ‖φ (b j : K)‖))
            (fun i' _ => Finset.sum_nonneg fun j _ =>
              mul_nonneg (abs_nonneg _)
                (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)))
            (Finset.mem_univ i)
        calc
          (∑ j : Fin n, |(M_tr.adjugate i j : ℝ)| *
              ((1 + ∑ φ : (K →+* ℂ), ‖φ (b j : K)‖) * (M_exp * (N₀ : ℝ) ^ (1 / (n : ℝ)))))
            = (∑ j : Fin n, |(M_tr.adjugate i j : ℝ)| * (1 + ∑ φ : (K →+* ℂ), ‖φ (b j : K)‖)) *
                (M_exp * (N₀ : ℝ) ^ (1 / (n : ℝ))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ C_tr * (M_exp * (N₀ : ℝ) ^ (1 / (n : ℝ))) :=
              mul_le_mul_of_nonneg_right hrow_le
                (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hN₀_pos.le _))
    _ ≤ C_bal * (N₀ : ℝ) ^ (1 / (n : ℝ)) := by
        have hN_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) ^ (1 / (n : ℝ)) := by
          have h1 : (1 : ℝ) ≤ (N₀ : ℝ) := by
            have : 1 ≤ N₀ := Nat.one_le_iff_ne_zero.mpr (by
              have : (0 : ℝ) < (N₀ : ℝ) := hN₀_pos
              exact_mod_cast this.ne')
            exact_mod_cast this
          exact Real.one_le_rpow h1 (by positivity)
        dsimp [C_bal]
        nlinarith


/-! ## Section 3: Degree-1 Quotient Characters, Dual-Trace Spacing, and Wilson's Bound -/

/-- For any ideal `I` of `𝓞 K` of prime absolute norm `p = Ideal.absNorm I`, the quotient ring
`𝓞 K ⧸ I` is canonically isomorphic to `ZMod p`, and the basis-residue vector `r : Fin n → ℤ`
expresses `Ideal.Quotient.mk I` as an integer linear form modulo `p`. -/
private lemma degree_one_quotient_equiv {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hp : (Ideal.absNorm I).Prime) :
    ∃ (e : (𝓞 K ⧸ I) ≃+* ZMod (Ideal.absNorm I))
      (r : Fin (Module.finrank ℚ K) → ℤ),
      (∀ x : 𝓞 K,
        e (Ideal.Quotient.mk I x) =
          ((∑ i : Fin (Module.finrank ℚ K),
            (intBasisFin K).repr x i * r i : ℤ) : ZMod (Ideal.absNorm I))) ∧
      (∀ x : 𝓞 K,
        x ∈ I ↔
          (Ideal.absNorm I : ℤ) ∣
            ∑ i : Fin (Module.finrank ℚ K), (intBasisFin K).repr x i * r i) ∧
      (∀ (x : 𝓞 K) (k : ℕ),
        (Real.fourierChar (((k : ℝ) *
            (∑ i : Fin (Module.finrank ℚ K),
              ((intBasisFin K).repr x i : ℝ) * (r i : ℝ))) /
            (Ideal.absNorm I : ℝ)) : ℂ) =
          (Real.fourierChar (((k * (e (Ideal.Quotient.mk I x)).val : ℕ) : ℝ) /
            (Ideal.absNorm I : ℝ)) : ℂ)) := by
  let p : ℕ := Ideal.absNorm I
  have hp_prime : p.Prime := hp
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hchar : CharP (𝓞 K ⧸ I) p := by
    refine ⟨fun k => ?_⟩
    have h1 : (k : 𝓞 K ⧸ I) = 0 ↔ ((k : ℤ) : 𝓞 K) ∈ I := by
      rw [← map_natCast (Ideal.Quotient.mk I) k, Ideal.Quotient.eq_zero_iff_mem]
      simp
    rw [h1]
    have hcomap := Ideal.span_singleton_absNorm (I := I) hp
    have hmem : ((k : ℤ) : 𝓞 K) ∈ I ↔ (k : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 K)) I := Iff.rfl
    rw [hmem, ← hcomap, Ideal.mem_span_singleton]
    exact Int.ofNat_dvd
  have hcard_quot : Nat.card (𝓞 K ⧸ I) = p := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  have hfin_quot : Finite (𝓞 K ⧸ I) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_quot]; exact hp_prime.ne_zero)
  have hne_top : I ≠ ⊤ := by
    intro htop
    have : p = 1 := by
      dsimp [p]
      rw [htop, Ideal.absNorm_apply, Submodule.cardQuot_top]
    exact hp_prime.ne_one this
  have hnontriv : Nontrivial (𝓞 K ⧸ I) := by
    refine ⟨⟨0, 1, fun h01 => hne_top ?_⟩⟩
    refine Ideal.eq_top_of_isUnit_mem I ?_ isUnit_one
    have hmem : (1 : 𝓞 K) ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h01.symm)
    exact hmem
  let φ : ZMod p →+* (𝓞 K ⧸ I) := ZMod.castHom (dvd_refl p) (𝓞 K ⧸ I)
  have hbij : Function.Bijective φ := by
    have hinj : Function.Injective φ := φ.injective
    have hfinZ : Fintype (ZMod p) := inferInstance
    let fQ : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite (𝓞 K ⧸ I)
    have hcard_eq : Fintype.card (ZMod p) = @Fintype.card (𝓞 K ⧸ I) fQ := by
      rw [ZMod.card p, ← Nat.card_eq_fintype_card, hcard_quot]
    exact (@Fintype.bijective_iff_injective_and_card (ZMod p) (𝓞 K ⧸ I) hfinZ fQ φ).mpr
      ⟨hinj, hcard_eq⟩
  let e : (𝓞 K ⧸ I) ≃+* ZMod p := (RingEquiv.ofBijective φ hbij).symm
  let b := intBasisFin K
  let r : Fin (Module.finrank ℚ K) → ℤ :=
    fun i => ((e (Ideal.Quotient.mk I (b i))).val : ℤ)
  have hr_cast : ∀ i : Fin (Module.finrank ℚ K),
      (r i : ZMod p) = e (Ideal.Quotient.mk I (b i)) := by
    intro i
    dsimp [r]
    simp
  have hlin : ∀ x : 𝓞 K,
      e (Ideal.Quotient.mk I x) =
        ((∑ i : Fin (Module.finrank ℚ K), b.repr x i * r i : ℤ) : ZMod p) := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul (b i) (b.repr x i), map_mul, map_mul, map_intCast,
      map_intCast, hr_cast i]
  refine ⟨e, r, hlin, ?_, ?_⟩
  · intro x
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff e e.injective, hlin x,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  · intro x k
    let Sx : ℤ := ∑ i : Fin (Module.finrank ℚ K), b.repr x i * r i
    let ux : ℕ := (e (Ideal.Quotient.mk I x)).val
    have hmod_eq : (Sx : ZMod p) = ((ux : ℤ) : ZMod p) := by
      rw [← hlin x]
      simp [ux]
    have hdvd : (p : ℤ) ∣ (Sx - (ux : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact hmod_eq
    rcases hdvd with ⟨q, hq⟩
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have harg :
        ((k : ℝ) * (∑ i : Fin (Module.finrank ℚ K), (b.repr x i : ℝ) * (r i : ℝ))) / (p : ℝ) =
          ((k * ux : ℕ) : ℝ) / (p : ℝ) + ((k : ℤ) * q : ℤ) := by
      have hSx : (∑ i : Fin (Module.finrank ℚ K), (b.repr x i : ℝ) * (r i : ℝ)) = (Sx : ℝ) := by
        dsimp [Sx]; push_cast; rfl
      rw [hSx]
      have hSx_eq : (Sx : ℝ) = (ux : ℝ) + (p : ℝ) * (q : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) hq
        push_cast at this
        linarith
      rw [hSx_eq]
      push_cast
      field_simp [hp_ne]
    rw [harg, AddChar.map_add_eq_mul, Circle.coe_mul, fourierChar_coe_int ((k : ℤ) * q), mul_one]

/-- 1D Plancherel missing-residue lower bound on `ZMod p` for `p = Ideal.absNorm I` prime:
if `A` hits `(A.image (Ideal.Quotient.mk I)).card` residue classes modulo `I`, then the nontrivial
additive character sums of `A` modulo `I` dominate `((p - |A mod I|) / p) * |A|^2`. -/
private lemma missing_classes_mul_sq_le_char_sum {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hp : (Ideal.absNorm I).Prime)
    (e : (𝓞 K ⧸ I) ≃+* ZMod (Ideal.absNorm I)) (A : Finset (𝓞 K)) :
    (((Ideal.absNorm I - (A.image (Ideal.Quotient.mk I)).card : ℕ) : ℝ) /
        (Ideal.absNorm I : ℝ)) * (A.card : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Ico 1 (Ideal.absNorm I),
        ‖∑ x ∈ A,
          (Real.fourierChar (((k * (e (Ideal.Quotient.mk I x)).val : ℕ) : ℝ) /
            (Ideal.absNorm I : ℝ)) : ℂ)‖ ^ 2 := by
  let p : ℕ := Ideal.absNorm I
  have hp_pos : 0 < p := hp.pos
  have hp_ge1 : 1 ≤ p := hp.one_le
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let g : (𝓞 K ⧸ I) → Fin p := fun q => ⟨(e q).val, ZMod.val_lt (e q)⟩
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hq
    have hval : (e q₁).val = (e q₂).val := congrArg Fin.val hq
    have he : e q₁ = e q₂ := by
      rw [← ZMod.natCast_zmod_val (e q₁), ← ZMod.natCast_zmod_val (e q₂), hval]
    exact e.injective he
  let f : 𝓞 K → Fin p := fun x => g (Ideal.Quotient.mk I x)
  have himg_card : (A.image f).card = (A.image (Ideal.Quotient.mk I)).card := by
    have hcomp : A.image f = (A.image (Ideal.Quotient.mk I)).image g := by
      rw [Finset.image_image]; rfl
    rw [hcomp, Finset.card_image_of_injective _ hg_inj]
  have himg_le_p : (A.image (Ideal.Quotient.mk I)).card ≤ p := by
    rw [← himg_card]
    exact (Finset.card_le_univ (A.image f)).trans (by simp [p])
  let c : Fin p → ℝ := fun y => ((A.filter (fun x => f x = y)).card : ℝ)
  have hc_nn : ∀ y : Fin p, 0 ≤ c y := fun y => Nat.cast_nonneg _
  have hc_zero : ∀ y : Fin p, y ∉ A.image f → c y = 0 := by
    intro y hy
    dsimp [c]
    suffices A.filter (fun x => f x = y) = ∅ by simp [this]
    rw [Finset.filter_eq_empty_iff]
    intro x hx hfx
    exact hy (Finset.mem_image.mpr ⟨x, hx, hfx⟩)
  have hsum_c_img : ∑ y ∈ A.image f, c y = (A.card : ℝ) := by
    dsimp [c]
    exact_mod_cast (Finset.card_eq_sum_card_image f A).symm
  have hsum_c_sq_eq : ∑ y ∈ A.image f, c y ^ 2 = ∑ y : Fin p, c y ^ 2 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    rw [hc_zero y hy, sq, zero_mul]
  have hcs : (A.card : ℝ) ^ 2 ≤ ((A.image f).card : ℝ) * ∑ y : Fin p, c y ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (A.image f) (fun _ => (1 : ℝ)) c
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      hsum_c_img, hsum_c_sq_eq] at h1
    exact h1
  -- 1D Parseval identity on `Fin p`
  have hfiber : ∀ k : ℕ,
      (∑ x ∈ A, (Real.fourierChar (((k * (e (Ideal.Quotient.mk I x)).val : ℕ) : ℝ) / (p : ℝ)) : ℂ)) =
        ∑ y : Fin p, (c y : ℂ) * (Real.fourierChar (((k * y.val : ℕ) : ℝ) / (p : ℝ)) : ℂ) := by
    intro k
    have hpart :
        (∑ x ∈ A, (Real.fourierChar (((k * (f x).val : ℕ) : ℝ) / (p : ℝ)) : ℂ)) =
          ∑ y ∈ A.image f,
            ∑ x ∈ A.filter (fun x => f x = y),
              (Real.fourierChar (((k * (f x).val : ℕ) : ℝ) / (p : ℝ)) : ℂ) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hx => Finset.mem_image_of_mem f hx) _).symm
    change (∑ x ∈ A, (Real.fourierChar (((k * (f x).val : ℕ) : ℝ) / (p : ℝ)) : ℂ)) = _
    rw [hpart]
    have himg_to_univ :
        (∑ y ∈ A.image f,
          ∑ x ∈ A.filter (fun x => f x = y),
            (Real.fourierChar (((k * (f x).val : ℕ) : ℝ) / (p : ℝ)) : ℂ)) =
        ∑ y ∈ A.image f, (c y : ℂ) * (Real.fourierChar (((k * y.val : ℕ) : ℝ) / (p : ℝ)) : ℂ) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hconst :
          ∀ x ∈ A.filter (fun x => f x = y),
            (Real.fourierChar (((k * (f x).val : ℕ) : ℝ) / (p : ℝ)) : ℂ) =
              (Real.fourierChar (((k * y.val : ℕ) : ℝ) / (p : ℝ)) : ℂ) := by
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      simp [c]
    rw [himg_to_univ]
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    rw [hc_zero y hy]; simp
  have hparseval :
      (∑ k : Fin p,
        ‖∑ x ∈ A,
          (Real.fourierChar (((k.val * (e (Ideal.Quotient.mk I x)).val : ℕ) : ℝ) / (p : ℝ)) : ℂ)‖ ^ 2) =
        (p : ℝ) * ∑ y : Fin p, c y ^ 2 := by
    simp_rw [hfiber]
    apply Complex.ofReal_injective
    simp_rw [← Complex.normSq_eq_norm_sq]
    push_cast
    have hnorm_sq : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * starRingEnd ℂ z :=
      fun z => (Complex.mul_conj z).symm
    have hconj_fc : ∀ θ : ℝ, starRingEnd ℂ (Real.fourierChar θ : ℂ) = (Real.fourierChar (-θ) : ℂ) := fun θ => by rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
    simp_rw [hnorm_sq, map_sum, map_mul, hconj_fc, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext y₁
      rw [Finset.sum_comm]
    have hinner : ∀ y₁ : Fin p, ∀ y₂ : Fin p,
        (∑ k : Fin p,
          ((c y₁ : ℂ) * (Real.fourierChar (((k.val * y₁.val : ℕ) : ℝ) / (p : ℝ)) : ℂ)) *
            ((c y₂ : ℂ) * (Real.fourierChar (-(((k.val * y₂.val : ℕ) : ℝ) / (p : ℝ))) : ℂ))) =
          if y₁ = y₂ then (p : ℂ) * ((c y₁ : ℂ) ^ 2) else 0 := by
      intro y₁ y₂
      have hpull :
          (∑ k : Fin p,
            ((c y₁ : ℂ) * (Real.fourierChar (((k.val * y₁.val : ℕ) : ℝ) / (p : ℝ)) : ℂ)) *
              ((c y₂ : ℂ) * (Real.fourierChar (-(((k.val * y₂.val : ℕ) : ℝ) / (p : ℝ))) : ℂ))) =
          ((c y₁ : ℂ) * (c y₂ : ℂ)) *
            ∑ k : Fin p, (Real.fourierChar ((((y₁.val : ℤ) - (y₂.val : ℤ) : ℤ) : ℝ) * (k.val : ℝ) / (p : ℝ)) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hexp :
            (Real.fourierChar (((k.val * y₁.val : ℕ) : ℝ) / (p : ℝ)) : ℂ) *
              (Real.fourierChar (-(((k.val * y₂.val : ℕ) : ℝ) / (p : ℝ))) : ℂ) =
            (Real.fourierChar ((((y₁.val : ℤ) - (y₂.val : ℤ) : ℤ) : ℝ) * (k.val : ℝ) / (p : ℝ)) : ℂ) := by
          rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
          congr 2; push_cast; ring
        calc
          ((c y₁ : ℂ) * (Real.fourierChar (((k.val * y₁.val : ℕ) : ℝ) / (p : ℝ)) : ℂ)) *
              ((c y₂ : ℂ) * (Real.fourierChar (-(((k.val * y₂.val : ℕ) : ℝ) / (p : ℝ))) : ℂ))
            = ((c y₁ : ℂ) * (c y₂ : ℂ)) *
                ((Real.fourierChar (((k.val * y₁.val : ℕ) : ℝ) / (p : ℝ)) : ℂ) *
                  (Real.fourierChar (-(((k.val * y₂.val : ℕ) : ℝ) / (p : ℝ))) : ℂ)) := by ring
          _ = _ := by rw [hexp]
      rw [hpull, sum_fourierChar_fin_div hp_ge1 ((y₁.val : ℤ) - (y₂.val : ℤ))]
      have hdvd_iff : ((p : ℤ) ∣ ((y₁.val : ℤ) - (y₂.val : ℤ))) ↔ y₁ = y₂ := by
        constructor
        · intro hdvd
          by_contra hne
          have hval_ne : y₁.val ≠ y₂.val := fun h => hne (Fin.ext h)
          have hy1 := y₁.isLt
          have hy2 := y₂.isLt
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · have hd2 : (p : ℤ) ∣ ((y₂.val : ℤ) - (y₁.val : ℤ)) := by
              have := hdvd.neg_right
              simpa only [neg_sub] using this
            have hle := Int.le_of_dvd (by omega) hd2
            omega
          · have hle := Int.le_of_dvd (by omega) hdvd
            omega
        · rintro rfl
          rw [sub_self]
          exact dvd_zero _
      by_cases hy : y₁ = y₂
      · subst hy
        rw [sub_self, ite_eq_left (dvd_zero _), ite_eq_left rfl, sq]
        ring
      · have hnd : ¬ ((p : ℤ) ∣ ((y₁.val : ℤ) - (y₂.val : ℤ))) := mt hdvd_iff.mp hy
        rw [ite_eq_right hnd, ite_eq_right hy, mul_zero]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    have hsum_y₂ :
        ∀ y₂ ∈ (Finset.univ : Finset (Fin p)),
          (∑ k : Fin p,
            ((c y₁ : ℂ) * (Real.fourierChar (((k.val : ℝ) * (y₁.val : ℝ)) / (p : ℝ)) : ℂ)) *
              ((c y₂ : ℂ) * (Real.fourierChar (-(((k.val : ℝ) * (y₂.val : ℝ)) / (p : ℝ))) : ℂ))) =
            if y₁ = y₂ then (p : ℂ) * ((c y₁ : ℂ) ^ 2) else 0 := by
      intro y₂ _
      rw [← hinner y₁ y₂]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; rfl
    rw [Finset.sum_congr rfl hsum_y₂, Finset.sum_eq_single y₁
      (fun y₂ _ hy => ite_eq_right (Ne.symm hy))
      (fun h => False.elim (h (Finset.mem_univ y₁)))]
    exact ite_eq_left rfl
  -- Split `k = 0` from `Finset.Ico 1 p`
  have hsplit_k :
      (∑ k : Fin p,
        ‖∑ x ∈ A,
          (Real.fourierChar (((k.val * (e (Ideal.Quotient.mk I x)).val : ℕ) : ℝ) / (p : ℝ)) : ℂ)‖ ^ 2) =
      (A.card : ℝ) ^ 2 +
        ∑ k ∈ Finset.Ico 1 p,
          ‖∑ x ∈ A,
            (Real.fourierChar (((k * (e (Ideal.Quotient.mk I x)).val : ℕ) : ℝ) / (p : ℝ)) : ℂ)‖ ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k => ‖∑ x ∈ A,
        (Real.fourierChar (((k * (e (Ideal.Quotient.mk I x)).val : ℕ) : ℝ) / (p : ℝ)) : ℂ)‖ ^ 2) p]
    have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    congr 1
    simp
  let S_osc : ℝ :=
    ∑ k ∈ Finset.Ico 1 p,
      ‖∑ x ∈ A,
        (Real.fourierChar (((k * (e (Ideal.Quotient.mk I x)).val : ℕ) : ℝ) / (p : ℝ)) : ℂ)‖ ^ 2
  have hS_nn : 0 ≤ S_osc := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_eq : S_osc = (p : ℝ) * (∑ y : Fin p, c y ^ 2) - (A.card : ℝ) ^ 2 := by
    dsimp [S_osc]; linarith [hparseval, hsplit_k]
  let H : ℝ := ((A.image f).card : ℝ)
  have hH_le_p : H ≤ (p : ℝ) := by
    dsimp [H]; rw [himg_card]; exact_mod_cast himg_le_p
  have hω_cast : ((p - (A.image (Ideal.Quotient.mk I)).card : ℕ) : ℝ) = (p : ℝ) - H := by
    dsimp [H]; rw [himg_card, Nat.cast_sub himg_le_p]
  rw [hω_cast, div_mul_eq_mul_div, div_le_iff₀ hpR_pos]
  calc
    ((p : ℝ) - H) * (A.card : ℝ) ^ 2
      = (p : ℝ) * (A.card : ℝ) ^ 2 - H * (A.card : ℝ) ^ 2 := by ring
    _ ≤ (p : ℝ) * (H * ∑ y : Fin p, c y ^ 2) - H * (A.card : ℝ) ^ 2 := by
        nlinarith [hcs, hpR_pos]
    _ = H * S_osc := by rw [hS_eq]; ring
    _ ≤ S_osc * (p : ℝ) := by nlinarith [hH_le_p, hS_nn]

/-- Principal-ideal dual-trace norm lower bound: if a nonzero integer linear form `L : Fin n → ℤ`
with `|L j| ≤ q * B` vanishes modulo `q` on every element of a nonzero ideal `I` of the PID `𝓞 K`,
then `1 ≤ (C_dual * B)^n * Ideal.absNorm I`. -/
private lemma div_principal_generator_norm_bound {K : Type*} [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)]
    {C_dual : ℝ} (hC_dual : 1 ≤ C_dual)
    (hdual : ∀ L : Fin (Module.finrank ℚ K) → ℤ,
      ∃ ξ : 𝓞 K,
        (L ≠ 0 → ξ ≠ 0) ∧
        (∀ y : 𝓞 K,
          Algebra.trace ℤ (𝓞 K) (ξ * y) =
            NumberField.discr K * ∑ j, (intBasisFin K).repr y j * L j) ∧
        (∀ B : ℝ, 0 ≤ B → (∀ j, |(L j : ℝ)| ≤ B) →
          ∀ φ : (K →+* ℂ), ‖φ (ξ : K)‖ ≤ C_dual * B))
    {L : Fin (Module.finrank ℚ K) → ℤ} (hL_ne : L ≠ 0)
    {q : ℕ} (hq_pos : 1 ≤ q) {B : ℝ} (hB_nn : 0 ≤ B)
    (hLB : ∀ j : Fin (Module.finrank ℚ K), |(L j : ℝ)| ≤ (q : ℝ) * B)
    {I : Ideal (𝓞 K)} (hI_ne : I ≠ ⊥)
    (hdvd_I : ∀ y ∈ I, (q : ℤ) ∣ ∑ j : Fin (Module.finrank ℚ K), (intBasisFin K).repr y j * L j) :
    (1 : ℝ) ≤ (C_dual * B) ^ (Module.finrank ℚ K) * (Ideal.absNorm I : ℝ) := by
  let n : ℕ := Module.finrank ℚ K
  let b := intBasisFin K
  let M := Algebra.traceMatrix ℤ b
  let α : 𝓞 K := Submodule.IsPrincipal.generator I
  have hI_span : Ideal.span ({α} : Set (𝓞 K)) = I :=
    Submodule.IsPrincipal.span_singleton_generator I
  have hα_mem : α ∈ I := Submodule.IsPrincipal.generator_mem I
  have hα_ne : α ≠ 0 := by
    intro h0
    apply hI_ne
    rw [← hI_span, h0]
    simp
  obtain ⟨ξ, hξ_ne0, hξ_tr, hξ_emb⟩ := hdual L
  have hξ_ne : ξ ≠ 0 := hξ_ne0 hL_ne
  have hqB_nn : 0 ≤ (q : ℝ) * B := mul_nonneg (Nat.cast_nonneg q) hB_nn
  have hφ_bound : ∀ φ : (K →+* ℂ), ‖φ (ξ : K)‖ ≤ C_dual * ((q : ℝ) * B) :=
    hξ_emb ((q : ℝ) * B) hqB_nn hLB
  have hdvd_repr : ∀ k : Fin n, (q : ℤ) ∣ b.repr (ξ * α) k := by
    intro k
    have hdiscr_eq := discr_mul_intBasisFin_repr (ξ * α) k
    have hrhs :
        (∑ j : Fin n, M.adjugate k j * Algebra.trace ℤ (𝓞 K) ((ξ * α) * b j)) =
          NumberField.discr K *
            ∑ j : Fin n, M.adjugate k j * (∑ i : Fin n, b.repr (α * b j) i * L i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc ξ α (b j), hξ_tr (α * b j)]
      ring
    rw [hrhs] at hdiscr_eq
    have hrepr_eq :
        b.repr (ξ * α) k =
          ∑ j : Fin n, M.adjugate k j * (∑ i : Fin n, b.repr (α * b j) i * L i) :=
      mul_left_cancel₀ (NumberField.discr_ne_zero K) hdiscr_eq
    rw [hrepr_eq]
    refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
    exact hdvd_I (α * b j) (I.mul_mem_right (b j) hα_mem)
  choose d hd using hdvd_repr
  let γ : 𝓞 K := ∑ k : Fin n, d k • b k
  have hξα_eq : ξ * α = (q : 𝓞 K) * γ := by
    conv_lhs => rw [← b.sum_repr (ξ * α)]
    dsimp [γ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd k, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have : ξ * α = 0 := by rw [hξα_eq, h0, mul_zero]
    exact mul_ne_zero hξ_ne hα_ne this
  have hγ_norm_ge1 : 1 ≤ Ideal.absNorm (Ideal.span ({γ} : Set (𝓞 K))) := by
    rw [Ideal.absNorm_span_singleton]
    have hγK : (γ : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).mpr hγ_ne
    have hnormQ : Algebra.norm ℚ (γ : K) ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hγK
    have hnormZ : Algebra.norm ℤ γ ≠ 0 := by
      intro h0
      apply hnormQ
      rw [← Algebra.coe_norm_int γ, h0]
      simp
    exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hnormZ)
  have hq_norm : Ideal.absNorm (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))) = q ^ n := by
    rw [Ideal.absNorm_span_singleton]
    have halg : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by simp
    rw [halg, Algebra.norm_algebraMap, RingOfIntegers.rank K]
    change ((q : ℤ) ^ n).natAbs = q ^ n
    rw [Int.natAbs_pow, Int.natAbs_natCast]
  have hnorm_eq :
      q ^ n * Ideal.absNorm (Ideal.span ({γ} : Set (𝓞 K))) =
        Ideal.absNorm (Ideal.span ({ξ} : Set (𝓞 K))) * Ideal.absNorm I := by
    have hspan_eq :
        Ideal.span ({ξ} : Set (𝓞 K)) * I =
          Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K)) * Ideal.span ({γ} : Set (𝓞 K)) := by
      rw [← hI_span, Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_mul_span_singleton, hξα_eq]
    have hmap := congrArg Ideal.absNorm hspan_eq
    rw [map_mul, map_mul, hq_norm] at hmap
    exact hmap.symm
  have hξ_norm_le :
      (Ideal.absNorm (Ideal.span ({ξ} : Set (𝓞 K))) : ℝ) ≤ (C_dual * ((q : ℝ) * B)) ^ n := by
    have h1 : ((Ideal.absNorm (Ideal.span ({ξ} : Set (𝓞 K))) : ℕ) : ℤ) = |Algebra.norm ℤ ξ| := by
      rw [Ideal.absNorm_span_singleton, Int.natCast_natAbs]
    have h2 : ((Ideal.absNorm (Ideal.span ({ξ} : Set (𝓞 K))) : ℕ) : ℚ) =
        |Algebra.norm ℚ (ξ : K)| := by
      rw [← Algebra.coe_norm_int ξ, ← Int.cast_abs]
      exact_mod_cast h1
    have h3 : (Ideal.absNorm (Ideal.span ({ξ} : Set (𝓞 K))) : ℝ) =
        |(Algebra.norm ℚ (ξ : K) : ℝ)| := by
      have h3' : ((Ideal.absNorm (Ideal.span ({ξ} : Set (𝓞 K))) : ℕ) : ℝ) =
          ((|Algebra.norm ℚ (ξ : K)| : ℚ) : ℝ) := by
        exact_mod_cast h2
      simpa only [Rat.cast_abs] using h3'
    have hC_prod := Algebra.norm_eq_prod_embeddings ℚ ℂ (ξ : K)
    let hEquiv : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ) :=
      { toFun := AlgHom.toRingHom
        invFun := fun f => f.toRatAlgHom
        left_inv := fun f => by ext; rfl
        right_inv := fun f => by ext; rfl }
    have hnormC : |(Algebra.norm ℚ (ξ : K) : ℝ)| = ∏ φ : (K →+* ℂ), ‖φ (ξ : K)‖ := by
      calc
        |(Algebra.norm ℚ (ξ : K) : ℝ)|
          = ‖((Algebra.norm ℚ (ξ : K) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (ξ : K))‖ := by simp
        _ = ‖∏ σ : (K →ₐ[ℚ] ℂ), σ (ξ : K)‖ := by rw [hC_prod]
        _ = ∏ σ : (K →ₐ[ℚ] ℂ), ‖σ (ξ : K)‖ := norm_prod _ _
        _ = ∏ φ : (K →+* ℂ), ‖φ (ξ : K)‖ :=
            Equiv.prod_comp hEquiv (fun φ : (K →+* ℂ) => ‖φ (ξ : K)‖)
    rw [h3, hnormC]
    have hprod_le :
        ∀ s : Finset (K →+* ℂ),
          ∏ φ ∈ s, ‖φ (ξ : K)‖ ≤ ∏ _φ ∈ s, (C_dual * ((q : ℝ) * B)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert φ s hφ ih =>
        rw [Finset.prod_insert hφ, Finset.prod_insert hφ]
        exact mul_le_mul (hφ_bound φ) ih
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (by linarith) hqB_nn)
    calc
      (∏ φ : (K →+* ℂ), ‖φ (ξ : K)‖)
        ≤ ∏ _φ : (K →+* ℂ), (C_dual * ((q : ℝ) * B)) := hprod_le Finset.univ
      _ = (C_dual * ((q : ℝ) * B)) ^ (Fintype.card (K →+* ℂ)) := by simp
      _ = (C_dual * ((q : ℝ) * B)) ^ n := by rw [NumberField.Embeddings.card K ℂ]
  have hqR_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
  have hmain :
      (q : ℝ) ^ n ≤ (q : ℝ) ^ n * ((C_dual * B) ^ n * (Ideal.absNorm I : ℝ)) := by
    calc
      (q : ℝ) ^ n
        = (q : ℝ) ^ n * 1 := (mul_one _).symm
      _ ≤ (q : ℝ) ^ n * (Ideal.absNorm (Ideal.span ({γ} : Set (𝓞 K))) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hγ_norm_ge1) hqR_pos.le
      _ = (Ideal.absNorm (Ideal.span ({ξ} : Set (𝓞 K))) : ℝ) * (Ideal.absNorm I : ℝ) := by
          exact_mod_cast hnorm_eq
      _ ≤ (C_dual * ((q : ℝ) * B)) ^ n * (Ideal.absNorm I : ℝ) :=
          mul_le_mul_of_nonneg_right hξ_norm_le (Nat.cast_nonneg _)
      _ = (q : ℝ) ^ n * ((C_dual * B) ^ n * (Ideal.absNorm I : ℝ)) := by
          rw [show C_dual * ((q : ℝ) * B) = (q : ℝ) * (C_dual * B) by ring, mul_pow, mul_assoc]
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hmain) hqR_pos

private lemma mem_left_right_of_mem_mul {R : Type*} [CommRing R] {I J : Ideal R} {y : R}
    (hy : y ∈ I * J) : y ∈ I ∧ y ∈ J :=
  ⟨Ideal.mul_le_left hy, Ideal.mul_le_right hy⟩

/-- Dual-trace well-spacing on `(ℝ/ℤ)^n` for degree-1 prime ideal characters of a PID `𝓞 K`. -/
private lemma degree_one_char_well_spaced {K : Type*} [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)]
    {C_dual : ℝ} (hC_dual : 1 ≤ C_dual)
    (hdual : ∀ L : Fin (Module.finrank ℚ K) → ℤ,
      ∃ ξ : 𝓞 K,
        (L ≠ 0 → ξ ≠ 0) ∧
        (∀ y : 𝓞 K,
          Algebra.trace ℤ (𝓞 K) (ξ * y) =
            NumberField.discr K * ∑ j, (intBasisFin K).repr y j * L j) ∧
        (∀ B : ℝ, 0 ≤ B → (∀ j, |(L j : ℝ)| ≤ B) →
          ∀ φ : (K →+* ℂ), ‖φ (ξ : K)‖ ≤ C_dual * B))
    {Q : ℝ} (hQ : 2 ≤ Q)
    (P : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hP : ∀ 𝔭 ∈ P, (Ideal.absNorm 𝔭.asIdeal).Prime ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ Q)
    (rVec : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → Fin (Module.finrank ℚ K) → ℤ)
    (hr_mem : ∀ 𝔭 ∈ P, ∀ x : 𝓞 K,
      x ∈ 𝔭.asIdeal ↔
        (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣
          ∑ i : Fin (Module.finrank ℚ K), (intBasisFin K).repr x i * rVec 𝔭 i)
    {𝔭₁ 𝔭₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {k₁ k₂ : ℕ}
    (h𝔭₁ : 𝔭₁ ∈ P) (hk₁_lo : 1 ≤ k₁) (hk₁_hi : k₁ < Ideal.absNorm 𝔭₁.asIdeal)
    (h𝔭₂ : 𝔭₂ ∈ P) (hk₂_lo : 1 ≤ k₂) (hk₂_hi : k₂ < Ideal.absNorm 𝔭₂.asIdeal)
    (hne : (𝔭₁, k₁) ≠ (𝔭₂, k₂)) (z : Fin (Module.finrank ℚ K) → ℤ) :
    ∃ j : Fin (Module.finrank ℚ K),
      1 / (4 * C_dual * Q ^ (2 / (Module.finrank ℚ K : ℝ))) ≤
        |((k₁ : ℝ) * (rVec 𝔭₁ j : ℝ)) / (Ideal.absNorm 𝔭₁.asIdeal : ℝ) -
          ((k₂ : ℝ) * (rVec 𝔭₂ j : ℝ)) / (Ideal.absNorm 𝔭₂.asIdeal : ℝ) - (z j : ℝ)| := by
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : 1 ≤ n := Module.finrank_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let b := intBasisFin K
  have hQ_pos : 0 < Q := by linarith
  let δ : ℝ := 1 / (4 * C_dual * Q ^ (2 / (n : ℝ)))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have h1 : 0 < C_dual := by linarith
    have h2 : 0 < Q ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hQ_pos _
    positivity
  have hCδ_pow : (C_dual * δ) ^ n * Q ^ 2 = (1 / 4 : ℝ) ^ n := by
    have hC_ne : C_dual ≠ 0 := by linarith
    have hQr_pos : 0 < Q ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hQ_pos _
    have hCδ : C_dual * δ = (1 / 4 : ℝ) * (Q ^ (2 / (n : ℝ)))⁻¹ := by
      dsimp [δ]
      field_simp [hC_ne, hQr_pos.ne']
    have hQr_pow : (Q ^ (2 / (n : ℝ))) ^ n = Q ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]
      have : (2 / (n : ℝ)) * (n : ℝ) = 2 := by field_simp [hnR_pos.ne']
      rw [this]
      norm_num
    rw [hCδ, mul_pow, inv_pow, hQr_pow]
    have hQ2_ne : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ_pos.ne'
    field_simp [hQ2_ne]
  have hquarter_pow_lt1 : (1 / 4 : ℝ) ^ n < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  by_contra hnot
  push Not at hnot
  obtain ⟨hp₁_prime, hp₁_le_Q⟩ := hP 𝔭₁ h𝔭₁
  obtain ⟨hp₂_prime, hp₂_le_Q⟩ := hP 𝔭₂ h𝔭₂
  let p₁ : ℕ := Ideal.absNorm 𝔭₁.asIdeal
  let p₂ : ℕ := Ideal.absNorm 𝔭₂.asIdeal
  have hp₁Z_prime : Prime (p₁ : ℤ) := Nat.prime_iff_prime_int.mp hp₁_prime
  have h1_not_mem₁ : (1 : 𝓞 K) ∉ 𝔭₁.asIdeal := by
    intro h1
    exact 𝔭₁.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let I : Ideal (𝓞 K) := 𝔭₁.asIdeal * 𝔭₂.asIdeal
  have hI_ne : I ≠ ⊥ := mul_ne_zero 𝔭₁.ne_bot 𝔭₂.ne_bot
  have hI_norm_le : (Ideal.absNorm I : ℝ) ≤ Q ^ 2 := by
    have hm : Ideal.absNorm I = p₁ * p₂ := map_mul Ideal.absNorm 𝔭₁.asIdeal 𝔭₂.asIdeal
    rw [hm, Nat.cast_mul, sq]
    exact mul_le_mul hp₁_le_Q hp₂_le_Q (Nat.cast_nonneg _) hQ_pos.le
  have hmem₁ := hr_mem 𝔭₁ h𝔭₁
  have hmem₂ := hr_mem 𝔭₂ h𝔭₂
  by_cases hp_eq : p₁ = p₂
  · let L : Fin n → ℤ :=
      fun i => (k₁ : ℤ) * rVec 𝔭₁ i - (k₂ : ℤ) * rVec 𝔭₂ i - (p₁ : ℤ) * z i
    have hL_ne : L ≠ 0 := by
      intro hL0
      have hLi : ∀ i : Fin n, L i = 0 := fun i => congrFun hL0 i
      by_cases h𝔭_eq : 𝔭₁ = 𝔭₂
      · subst h𝔭_eq
        have hk_ne : k₁ ≠ k₂ := fun hk => hne (Prod.ext rfl hk)
        have hd_ndvd : ¬ ((p₁ : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ))) := by
          intro hdvd
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have hd2 : (p₁ : ℤ) ∣ ((k₂ : ℤ) - (k₁ : ℤ)) := by
              simpa only [neg_sub] using hdvd.neg_right
            have hle := Int.le_of_dvd (by omega) hd2
            dsimp [p₁] at hle; omega
          · have hle := Int.le_of_dvd (by omega) hdvd
            dsimp [p₁] at hle; omega
        have hdvd_prod :
            (p₁ : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) * (∑ i : Fin n, b.repr 1 i * rVec 𝔭₁ i) := by
          refine ⟨∑ i : Fin n, b.repr 1 i * z i, ?_⟩
          have hzero : ∑ i : Fin n, b.repr 1 i * L i = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hLi i, mul_zero]
          have hident :
              ((k₁ : ℤ) - (k₂ : ℤ)) * (∑ i : Fin n, b.repr 1 i * rVec 𝔭₁ i) -
                (p₁ : ℤ) * (∑ i : Fin n, b.repr 1 i * z i) =
              ∑ i : Fin n, b.repr 1 i * L i := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by dsimp [L]; ring
          linarith
        rcases hp₁Z_prime.dvd_or_dvd hdvd_prod with hd1 | hd2
        · exact hd_ndvd hd1
        · exact h1_not_mem₁ ((hmem₁ 1).mpr hd2)
      · have hnot_le : ¬ (𝔭₁.asIdeal ≤ 𝔭₂.asIdeal) := by
          intro hle
          have heq := (𝔭₁.isMaximal.eq_of_le 𝔭₂.isPrime.ne_top hle).symm
          exact h𝔭_eq (IsDedekindDomain.HeightOneSpectrum.ext heq.symm)
        obtain ⟨x, hx₁, hx₂⟩ := Set.not_subset.mp hnot_le
        have hdvd₁ : (p₁ : ℤ) ∣ ∑ i : Fin n, b.repr x i * rVec 𝔭₁ i := (hmem₁ x).mp hx₁
        have hdvd_k₂ :
            (p₁ : ℤ) ∣ (k₂ : ℤ) * (∑ i : Fin n, b.repr x i * rVec 𝔭₂ i) := by
          have hzero : ∑ i : Fin n, b.repr x i * L i = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hLi i, mul_zero]
          have hident :
              (k₂ : ℤ) * (∑ i : Fin n, b.repr x i * rVec 𝔭₂ i) =
                (k₁ : ℤ) * (∑ i : Fin n, b.repr x i * rVec 𝔭₁ i) -
                  (p₁ : ℤ) * (∑ i : Fin n, b.repr x i * z i) -
                  (∑ i : Fin n, b.repr x i * L i) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by dsimp [L]; ring
          rw [hident, hzero, sub_zero]
          exact dvd_sub (dvd_mul_of_dvd_right hdvd₁ _) (dvd_mul_right _ _)
        have hk₂_ndvd : ¬ ((p₁ : ℤ) ∣ (k₂ : ℤ)) := by
          intro hdvd
          have hle := Int.le_of_dvd (by omega : (0 : ℤ) < (k₂ : ℤ)) hdvd
          have hlt2 : k₂ < p₁ := by rw [hp_eq]; exact hk₂_hi
          omega
        rcases hp₁Z_prime.dvd_or_dvd hdvd_k₂ with hd1 | hd2
        · exact hk₂_ndvd hd1
        · have hd2' : (p₂ : ℤ) ∣ ∑ i : Fin n, b.repr x i * rVec 𝔭₂ i := by
            rwa [← hp_eq]
          exact hx₂ ((hmem₂ x).mpr hd2')
    have hLB : ∀ i : Fin n, |(L i : ℝ)| ≤ (p₁ : ℝ) * δ := by
      intro i
      have hp₁_ne : (p₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁_prime.ne_zero
      have hLi_R :
          (L i : ℝ) =
            (p₁ : ℝ) * (((k₁ : ℝ) * (rVec 𝔭₁ i : ℝ)) / (Ideal.absNorm 𝔭₁.asIdeal : ℝ) -
              ((k₂ : ℝ) * (rVec 𝔭₂ i : ℝ)) / (Ideal.absNorm 𝔭₂.asIdeal : ℝ) - (z i : ℝ)) := by
        have hp_eq_R : (Ideal.absNorm 𝔭₂.asIdeal : ℝ) = (p₁ : ℝ) := by
          exact_mod_cast hp_eq.symm
        have hp₁_R : (Ideal.absNorm 𝔭₁.asIdeal : ℝ) = (p₁ : ℝ) := rfl
        rw [hp_eq_R, hp₁_R]
        dsimp [L]
        push_cast
        field_simp [hp₁_ne]
      rw [hLi_R, abs_mul, abs_of_nonneg (Nat.cast_nonneg p₁)]
      exact mul_le_mul_of_nonneg_left (hnot i).le (Nat.cast_nonneg p₁)
    have hdvd_I : ∀ y ∈ I, (p₁ : ℤ) ∣ ∑ i : Fin n, b.repr y i * L i := by
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := mem_left_right_of_mem_mul hy
      have hd₁ : (p₁ : ℤ) ∣ ∑ i : Fin n, b.repr y i * rVec 𝔭₁ i := (hmem₁ y).mp hy₁
      have hd₂ : (p₁ : ℤ) ∣ ∑ i : Fin n, b.repr y i * rVec 𝔭₂ i := by
        have : (p₂ : ℤ) ∣ ∑ i : Fin n, b.repr y i * rVec 𝔭₂ i := (hmem₂ y).mp hy₂
        rwa [← hp_eq] at this
      have hident :
          (∑ i : Fin n, b.repr y i * L i) =
            (k₁ : ℤ) * (∑ i : Fin n, b.repr y i * rVec 𝔭₁ i) -
              (k₂ : ℤ) * (∑ i : Fin n, b.repr y i * rVec 𝔭₂ i) -
              (p₁ : ℤ) * (∑ i : Fin n, b.repr y i * z i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp [L]; ring
      rw [hident]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hd₁ _) (dvd_mul_of_dvd_right hd₂ _))
        (dvd_mul_right _ _)
    have hlow :=
      div_principal_generator_norm_bound hC_dual hdual hL_ne hp₁_prime.one_le hδ_pos.le hLB
        hI_ne hdvd_I
    have hup :
        (C_dual * δ) ^ n * (Ideal.absNorm I : ℝ) ≤ (1 / 4 : ℝ) ^ n := by
      calc
        (C_dual * δ) ^ n * (Ideal.absNorm I : ℝ)
          ≤ (C_dual * δ) ^ n * Q ^ 2 :=
            mul_le_mul_of_nonneg_left hI_norm_le
              (pow_nonneg (mul_nonneg (by linarith) hδ_pos.le) n)
        _ = (1 / 4 : ℝ) ^ n := hCδ_pow
    linarith [hlow, hup, hquarter_pow_lt1]
  · let q : ℕ := p₁ * p₂
    have hq_ge1 : 1 ≤ q := Nat.mul_pos hp₁_prime.pos hp₂_prime.pos
    let L : Fin n → ℤ :=
      fun i => (p₂ : ℤ) * (k₁ : ℤ) * rVec 𝔭₁ i -
        (p₁ : ℤ) * (k₂ : ℤ) * rVec 𝔭₂ i - (q : ℤ) * z i
    have hL_ne : L ≠ 0 := by
      intro hL0
      have hLi : ∀ i : Fin n, L i = 0 := fun i => congrFun hL0 i
      have hdvd_p₁ :
          (p₁ : ℤ) ∣ (p₂ : ℤ) * ((k₁ : ℤ) * (∑ i : Fin n, b.repr 1 i * rVec 𝔭₁ i)) := by
        have hzero : ∑ i : Fin n, b.repr 1 i * L i = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hLi i, mul_zero]
        have hident :
            (p₂ : ℤ) * ((k₁ : ℤ) * (∑ i : Fin n, b.repr 1 i * rVec 𝔭₁ i)) =
              (p₁ : ℤ) * ((k₂ : ℤ) * (∑ i : Fin n, b.repr 1 i * rVec 𝔭₂ i) +
                (p₂ : ℤ) * (∑ i : Fin n, b.repr 1 i * z i)) +
                (∑ i : Fin n, b.repr 1 i * L i) := by
          dsimp [L, q]
          rw [Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hident, hzero, add_zero]
        exact dvd_mul_right _ _
      have hp₁_ndvd_p₂ : ¬ ((p₁ : ℤ) ∣ (p₂ : ℤ)) := by
        rw [Int.ofNat_dvd, Nat.dvd_prime hp₂_prime]
        rintro (h1 | h2)
        · exact hp₁_prime.ne_one h1
        · exact hp_eq h2
      have hp₁_ndvd_k₁ : ¬ ((p₁ : ℤ) ∣ (k₁ : ℤ)) := by
        intro hdvd
        have hle := Int.le_of_dvd (by omega : (0 : ℤ) < (k₁ : ℤ)) hdvd
        have hlt1 : k₁ < p₁ := hk₁_hi
        omega
      rcases hp₁Z_prime.dvd_or_dvd hdvd_p₁ with hd_p₂ | hd_rest
      · exact hp₁_ndvd_p₂ hd_p₂
      · rcases hp₁Z_prime.dvd_or_dvd hd_rest with hd_k₁ | hd_r₁
        · exact hp₁_ndvd_k₁ hd_k₁
        · exact h1_not_mem₁ ((hmem₁ 1).mpr hd_r₁)
    have hLB : ∀ i : Fin n, |(L i : ℝ)| ≤ (q : ℝ) * δ := by
      intro i
      have hp₁_ne : (p₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁_prime.ne_zero
      have hp₂_ne : (p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂_prime.ne_zero
      have hLi_R :
          (L i : ℝ) =
            (q : ℝ) * (((k₁ : ℝ) * (rVec 𝔭₁ i : ℝ)) / (Ideal.absNorm 𝔭₁.asIdeal : ℝ) -
              ((k₂ : ℝ) * (rVec 𝔭₂ i : ℝ)) / (Ideal.absNorm 𝔭₂.asIdeal : ℝ) - (z i : ℝ)) := by
        have hp₁_R : (Ideal.absNorm 𝔭₁.asIdeal : ℝ) = (p₁ : ℝ) := rfl
        have hp₂_R : (Ideal.absNorm 𝔭₂.asIdeal : ℝ) = (p₂ : ℝ) := rfl
        rw [hp₁_R, hp₂_R]
        dsimp [L, q]
        push_cast
        field_simp [hp₁_ne, hp₂_ne]
      rw [hLi_R, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      exact mul_le_mul_of_nonneg_left (hnot i).le (Nat.cast_nonneg q)
    have hdvd_I : ∀ y ∈ I, (q : ℤ) ∣ ∑ i : Fin n, b.repr y i * L i := by
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := mem_left_right_of_mem_mul hy
      rcases (hmem₁ y).mp hy₁ with ⟨u₁, hu₁⟩
      rcases (hmem₂ y).mp hy₂ with ⟨u₂, hu₂⟩
      refine ⟨(k₁ : ℤ) * u₁ - (k₂ : ℤ) * u₂ - ∑ i : Fin n, b.repr y i * z i, ?_⟩
      have hident :
          (∑ i : Fin n, b.repr y i * L i) =
            (p₂ : ℤ) * (k₁ : ℤ) * (∑ i : Fin n, b.repr y i * rVec 𝔭₁ i) -
              (p₁ : ℤ) * (k₂ : ℤ) * (∑ i : Fin n, b.repr y i * rVec 𝔭₂ i) -
              (q : ℤ) * (∑ i : Fin n, b.repr y i * z i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp [L]; ring
      rw [hident, hu₁, hu₂]
      dsimp [q]; ring
    have hlow :=
      div_principal_generator_norm_bound hC_dual hdual hL_ne hq_ge1 hδ_pos.le hLB hI_ne hdvd_I
    have hup :
        (C_dual * δ) ^ n * (Ideal.absNorm I : ℝ) ≤ (1 / 4 : ℝ) ^ n := by
      calc
        (C_dual * δ) ^ n * (Ideal.absNorm I : ℝ)
          ≤ (C_dual * δ) ^ n * Q ^ 2 :=
            mul_le_mul_of_nonneg_left hI_norm_le
              (pow_nonneg (mul_nonneg (by linarith) hδ_pos.le) n)
        _ = (1 / 4 : ℝ) ^ n := hCδ_pow
    linarith [hlow, hup, hquarter_pow_lt1]

/-- **Wilson's Degree-1 Missing-Residue Large Sieve Bound for Number Fields**
(`Harper 2004`, Proposition 9 & Corollary 9.1):
for any Principal Ideal Domain ring of integers `𝓞 K`, there exists `C_LS ≥ 1` such that for any
coordinate bound `N ≥ 1`, prime-norm cutoff `Q ≥ 2`, finite set `P` of degree-1 prime ideals of
`𝓞 K` of norm `≤ Q`, and finite subset `A ⊆ 𝓞 K` whose `intBasisFin K` coordinates are bounded by
`N`, we have
`|A| * ∑_{𝔭 ∈ P} (N𝔭 - |A mod 𝔭|) / N𝔭 ≤ C_LS * (N^{[K : ℚ]} + Q^2)`. -/
theorem wilson_degree_one_missing_classes_sum_le (K : Type*) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C_LS : ℝ, 1 ≤ C_LS ∧
      ∀ (N : ℕ), 1 ≤ N →
      ∀ (Q : ℝ), 2 ≤ Q →
      ∀ (P : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))),
        (∀ 𝔭 ∈ P, (Ideal.absNorm 𝔭.asIdeal).Prime ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ Q) →
      ∀ (A : Finset (𝓞 K)),
        (∀ x ∈ A, ∀ i : Fin (Module.finrank ℚ K),
          |((intBasisFin K).repr x i : ℝ)| ≤ (N : ℝ)) →
        (A.card : ℝ) *
            (∑ 𝔭 ∈ P,
              ((Ideal.absNorm 𝔭.asIdeal -
                (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card : ℕ) : ℝ) /
              (Ideal.absNorm 𝔭.asIdeal : ℝ)) ≤
          C_LS * ((N : ℝ) ^ (Module.finrank ℚ K) + Q ^ 2) := by
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : 1 ≤ n := Module.finrank_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let b := intBasisFin K
  obtain ⟨C_dual, hC_dual, hdual⟩ := exists_dual_trace_element K
  let C_LS : ℝ := 4 * ((32 * (n : ℝ)) ^ n + (18 * C_dual) ^ n)
  have hCLS_ge1 : 1 ≤ C_LS := by
    have h1 : (1 : ℝ) ≤ (32 * (n : ℝ)) ^ n := by
      refine one_le_pow₀ ?_
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    have h2 : (0 : ℝ) ≤ (18 * C_dual) ^ n := pow_nonneg (by linarith) n
    dsimp [C_LS]
    linarith
  refine ⟨C_LS, hCLS_ge1, fun N hN Q hQ P hP A hA => ?_⟩
  by_cases hA_empty : A = ∅
  · subst hA_empty
    have hnn : 0 ≤ C_LS * ((N : ℝ) ^ n + Q ^ 2) :=
      mul_nonneg (by linarith) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _))
    simpa using hnn
  have hA_card_pos : (0 : ℝ) < (A.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA_empty).card_pos
  -- Choose `e_𝔭` and `r_𝔭` for each `𝔭 ∈ P`
  have hquot_choice :
      ∀ 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        ∃ (r : Fin n → ℤ),
          (𝔭 ∈ P →
            (∀ x : 𝓞 K, x ∈ 𝔭.asIdeal ↔ (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ ∑ i : Fin n, b.repr x i * r i) ∧
            (((Ideal.absNorm 𝔭.asIdeal - (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card : ℕ) : ℝ) /
                (Ideal.absNorm 𝔭.asIdeal : ℝ)) * (A.card : ℝ) ^ 2 ≤
              ∑ k ∈ Finset.Ico 1 (Ideal.absNorm 𝔭.asIdeal),
                ‖∑ x ∈ A,
                  (Real.fourierChar (((k : ℝ) * (∑ i : Fin n, (b.repr x i : ℝ) * (r i : ℝ))) /
                    (Ideal.absNorm 𝔭.asIdeal : ℝ)) : ℂ)‖ ^ 2) := by
    intro 𝔭
    by_cases h𝔭 : 𝔭 ∈ P
    · obtain ⟨e, r, _, hmem_iff, hphase⟩ := degree_one_quotient_equiv (hP 𝔭 h𝔭).1
      refine ⟨r, fun _ => ⟨hmem_iff, ?_⟩⟩
      refine (missing_classes_mul_sq_le_char_sum (hP 𝔭 h𝔭).1 e A).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun x _ => (hphase x k).symm
    · exact ⟨fun _ => 0, fun h => False.elim (h𝔭 h)⟩
  choose rVec hrVec using hquot_choice
  -- Build the index set `R` of pairs `(𝔭, k)` with `𝔭 ∈ P` and `1 ≤ k < N𝔭`
  let mkPair : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → (ℕ ↪ IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ) :=
    fun 𝔭 => ⟨fun k => (𝔭, k), fun _ _ h => (Prod.mk.inj h).2⟩
  let R : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ) :=
    P.biUnion fun 𝔭 => (Finset.Ico 1 (Ideal.absNorm 𝔭.asIdeal)).map (mkPair 𝔭)
  have hmem_R :
      ∀ pk : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ,
        pk ∈ R ↔ pk.1 ∈ P ∧ 1 ≤ pk.2 ∧ pk.2 < Ideal.absNorm pk.1.asIdeal := by
    rintro ⟨𝔭, k⟩
    simp only [R, Finset.mem_biUnion, Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, b₀, ⟨h1, h2⟩, hpair⟩
      have hpair' : (a, b₀) = (𝔭, k) := hpair
      rcases Prod.mk.inj hpair' with ⟨rfl, rfl⟩
      exact ⟨ha, h1, h2⟩
    · rintro ⟨h𝔭, h1, h2⟩
      exact ⟨𝔭, h𝔭, k, ⟨h1, h2⟩, rfl⟩
  let t : (IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ) → Fin n → ℝ :=
    fun pk i => ((pk.2 : ℝ) * (rVec pk.1 i : ℝ)) / (Ideal.absNorm pk.1.asIdeal : ℝ)
  have hQ_pos : 0 < Q := by linarith
  have hQ_rpow_ge1 : (1 : ℝ) ≤ Q ^ (2 / (n : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  let δ : ℝ := 1 / (4 * C_dual * Q ^ (2 / (n : ℝ)))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have h1 : 0 < C_dual := by linarith
    have h2 : 0 < Q ^ (2 / (n : ℝ)) := by linarith
    positivity
  -- Prove `δ`-well-spacing of `t` modulo `ℤ^n`
  have hsep :
      ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ z : Fin n → ℤ,
        ∃ j : Fin n, δ ≤ |t r j - t s j - (z j : ℝ)| := by
    rintro ⟨𝔭₁, k₁⟩ hr₁ ⟨𝔭₂, k₂⟩ hr₂ hne z
    obtain ⟨h𝔭₁, hk₁_lo, hk₁_hi⟩ := (hmem_R (𝔭₁, k₁)).mp hr₁
    obtain ⟨h𝔭₂, hk₂_lo, hk₂_hi⟩ := (hmem_R (𝔭₂, k₂)).mp hr₂
    exact degree_one_char_well_spaced hC_dual hdual hQ P hP rVec
      (fun 𝔭 h𝔭 => (hrVec 𝔭 h𝔭).1) h𝔭₁ hk₁_lo hk₁_hi h𝔭₂ hk₂_lo hk₂_hi hne z
  -- Apply `torus_large_sieve` to the indicator `a` of `A` in `intBox n N`
  let reprMap : 𝓞 K ↪ (Fin n → ℤ) :=
    ⟨fun x i => b.repr x i, fun x₁ x₂ h => b.repr.injective (DFunLike.ext' h)⟩
  have hmap_sub : A.map reprMap ⊆ intBox n N := by
    intro m hm
    rcases Finset.mem_map.mp hm with ⟨x, hx, rfl⟩
    rw [mem_intBox_iff]
    intro i
    have hi := abs_le.mp (hA x hx i)
    exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  let a : (Fin n → ℤ) → ℂ := fun m => if m ∈ A.map reprMap then 1 else 0
  have ha_sq_sum : ∑ m ∈ intBox n N, ‖a m‖ ^ 2 = (A.card : ℝ) := by
    have hsub :
        ∑ m ∈ intBox n N, ‖a m‖ ^ 2 = ∑ m ∈ A.map reprMap, ‖a m‖ ^ 2 := by
      refine (Finset.sum_subset hmap_sub ?_).symm
      intro m _ hm_not
      have ha0 : a m = 0 := ite_eq_right hm_not
      simp [ha0]
    rw [hsub]
    have hconst : ∀ m ∈ A.map reprMap, ‖a m‖ ^ 2 = (1 : ℝ) := by
      intro m hm
      have ha1 : a m = 1 := ite_eq_left hm
      simp [ha1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_map, nsmul_eq_mul, mul_one]
  have hexp_A :
      ∀ pk : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ,
        (∑ m ∈ intBox n N, a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t pk j) : ℂ)) =
          ∑ x ∈ A,
            (Real.fourierChar (((pk.2 : ℝ) * (∑ i : Fin n, (b.repr x i : ℝ) * (rVec pk.1 i : ℝ))) /
              (Ideal.absNorm pk.1.asIdeal : ℝ)) : ℂ) := by
    intro pk
    have hsub :
        (∑ m ∈ intBox n N, a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t pk j) : ℂ)) =
          ∑ m ∈ A.map reprMap, a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t pk j) : ℂ) := by
      refine (Finset.sum_subset hmap_sub ?_).symm
      intro m _ hm_not
      have ha0 : a m = 0 := ite_eq_right hm_not
      simp [ha0]
    rw [hsub]
    have hones :
        (∑ m ∈ A.map reprMap, a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t pk j) : ℂ)) =
          ∑ m ∈ A.map reprMap, (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t pk j) : ℂ) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have ha1 : a m = 1 := ite_eq_left hm
      simp [ha1]
    rw [hones, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((b.repr x i : ℝ) * (((pk.2 : ℝ) * (rVec pk.1 i : ℝ)) /
        (Ideal.absNorm pk.1.asIdeal : ℝ))) =
      ((pk.2 : ℝ) * ((b.repr x i : ℝ) * (rVec pk.1 i : ℝ))) /
        (Ideal.absNorm pk.1.asIdeal : ℝ)
    ring
  have hLS := torus_large_sieve hn_pos hN hδ_pos R t hsep a
  rw [ha_sq_sum] at hLS
  -- Lower bound LHS of `hLS` by `(A.card : ℝ) ^ 2 * ∑ 𝔭 ∈ P, ω(𝔭) / N𝔭`
  have hlhs_eq :
      (∑ r ∈ R, ‖∑ m ∈ intBox n N, a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t r j) : ℂ)‖ ^ 2) =
        ∑ 𝔭 ∈ P,
          ∑ k ∈ Finset.Ico 1 (Ideal.absNorm 𝔭.asIdeal),
            ‖∑ x ∈ A,
              (Real.fourierChar (((k : ℝ) * (∑ i : Fin n, (b.repr x i : ℝ) * (rVec 𝔭 i : ℝ))) /
                (Ideal.absNorm 𝔭.asIdeal : ℝ)) : ℂ)‖ ^ 2 := by
    dsimp [R]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun 𝔭 _ => ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmk : mkPair 𝔭 k = (𝔭, k) := rfl
      rw [hmk, hexp_A (𝔭, k)]
    · intro 𝔭₁ _ 𝔭₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro pk h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨k₁, _, hpk₁⟩
      rcases Finset.mem_map.mp h₂ with ⟨k₂, _, hpk₂⟩
      apply hne
      have : (𝔭₁, k₁) = (𝔭₂, k₂) := hpk₁.trans hpk₂.symm
      exact (Prod.mk.inj this).1
  have hlhs_ge :
      (A.card : ℝ) ^ 2 *
        (∑ 𝔭 ∈ P,
          ((Ideal.absNorm 𝔭.asIdeal -
            (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card : ℕ) : ℝ) /
          (Ideal.absNorm 𝔭.asIdeal : ℝ)) ≤
      ∑ r ∈ R, ‖∑ m ∈ intBox n N, a m * (Real.fourierChar (∑ j : Fin n, (m j : ℝ) * t r j) : ℂ)‖ ^ 2 := by
    rw [hlhs_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun 𝔭 h𝔭 => ?_
    rw [mul_comm ((A.card : ℝ) ^ 2)]
    exact (hrVec 𝔭 h𝔭).2
  -- Upper bound `4 * (max (16 * n * (N + 1)) (⌈4 / δ⌉₊ + 1))^n` by `C_LS * (N^n + Q^2)`
  have hrhs_le :
      4 * ((max (16 * n * (N + 1)) (Nat.ceil (4 / δ) + 1) : ℕ) : ℝ) ^ n ≤
        C_LS * ((N : ℝ) ^ n + Q ^ 2) := by
    have hmax_pow :
        ((max (16 * n * (N + 1)) (Nat.ceil (4 / δ) + 1) : ℕ) : ℝ) ^ n ≤
          ((16 * n * (N + 1) : ℕ) : ℝ) ^ n + ((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ n := by
      rcases max_choice (16 * n * (N + 1)) (Nat.ceil (4 / δ) + 1) with h1 | h2
      · rw [h1]
        linarith [pow_nonneg (Nat.cast_nonneg (Nat.ceil (4 / δ) + 1) : (0 : ℝ) ≤ _) n]
      · rw [h2]
        linarith [pow_nonneg (Nat.cast_nonneg (16 * n * (N + 1)) : (0 : ℝ) ≤ _) n]
    have hN_term :
        ((16 * n * (N + 1) : ℕ) : ℝ) ^ n ≤ (32 * (n : ℝ)) ^ n * (N : ℝ) ^ n := by
      have hle_nat : 16 * n * (N + 1) ≤ 32 * n * N := by nlinarith
      have hle_R : ((16 * n * (N + 1) : ℕ) : ℝ) ≤ (32 * (n : ℝ)) * (N : ℝ) := by
        have : ((16 * n * (N + 1) : ℕ) : ℝ) ≤ ((32 * n * N : ℕ) : ℝ) := by
          exact_mod_cast hle_nat
        refine this.trans (le_of_eq ?_)
        push_cast; ring
      calc
        ((16 * n * (N + 1) : ℕ) : ℝ) ^ n
          ≤ ((32 * (n : ℝ)) * (N : ℝ)) ^ n :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hle_R n
        _ = (32 * (n : ℝ)) ^ n * (N : ℝ) ^ n := mul_pow _ _ _
    have hQ_term :
        ((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ n ≤ (18 * C_dual) ^ n * Q ^ 2 := by
      have h4δ : 4 / δ = 16 * C_dual * Q ^ (2 / (n : ℝ)) := by
        dsimp [δ]
        have hC_ne : C_dual ≠ 0 := by linarith
        have hQr_ne : Q ^ (2 / (n : ℝ)) ≠ 0 := by linarith
        field_simp [hC_ne, hQr_ne]
        norm_num
      have hceil_lt : (Nat.ceil (4 / δ) : ℝ) < 4 / δ + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by norm_num) hδ_pos.le)
      have hle_R :
          ((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ≤ (18 * C_dual) * Q ^ (2 / (n : ℝ)) := by
        push_cast
        have h2_le : (2 : ℝ) ≤ 2 * C_dual * Q ^ (2 / (n : ℝ)) := by
          nlinarith [hC_dual, hQ_rpow_ge1]
        linarith
      have hQr_pow : (Q ^ (2 / (n : ℝ))) ^ n = Q ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le]
        have : (2 / (n : ℝ)) * (n : ℝ) = 2 := by field_simp [hnR_pos.ne']
        rw [this]
        norm_num
      calc
        ((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ n
          ≤ ((18 * C_dual) * Q ^ (2 / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hle_R n
        _ = (18 * C_dual) ^ n * (Q ^ (2 / (n : ℝ))) ^ n := mul_pow _ _ _
        _ = (18 * C_dual) ^ n * Q ^ 2 := by rw [hQr_pow]
    dsimp [C_LS]
    have hnn1 : 0 ≤ (32 * (n : ℝ)) ^ n * Q ^ 2 :=
      mul_nonneg (pow_nonneg (by positivity) n) (sq_nonneg Q)
    have hnn2 : 0 ≤ (18 * C_dual) ^ n * (N : ℝ) ^ n :=
      mul_nonneg (pow_nonneg (by linarith) n) (pow_nonneg (Nat.cast_nonneg N) n)
    nlinarith [hmax_pow, hN_term, hQ_term, hnn1, hnn2]
  have hcomb :
      (A.card : ℝ) ^ 2 *
        (∑ 𝔭 ∈ P,
          ((Ideal.absNorm 𝔭.asIdeal -
            (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card : ℕ) : ℝ) /
          (Ideal.absNorm 𝔭.asIdeal : ℝ)) ≤
      (C_LS * ((N : ℝ) ^ n + Q ^ 2)) * (A.card : ℝ) :=
    (hlhs_ge.trans hLS).trans (mul_le_mul_of_nonneg_right hrhs_le hA_card_pos.le)
  have hcomb' :
      (A.card : ℝ) *
        ((A.card : ℝ) *
          (∑ 𝔭 ∈ P,
            ((Ideal.absNorm 𝔭.asIdeal -
              (A.image (Ideal.Quotient.mk 𝔭.asIdeal)).card : ℕ) : ℝ) /
            (Ideal.absNorm 𝔭.asIdeal : ℝ))) ≤
      (A.card : ℝ) * (C_LS * ((N : ℝ) ^ n + Q ^ 2)) := by
    linarith [hcomb]
  exact le_of_mul_le_mul_left hcomb' hA_card_pos

end TruthMines.Core.NumberTheory.EuclideanNumberFields
