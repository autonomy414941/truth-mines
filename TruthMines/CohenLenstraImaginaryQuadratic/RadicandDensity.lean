module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ZetaValues
public import TruthMines.CohenLenstraImaginaryQuadratic.MomentInversion
public import TruthMines.CohenLenstraImaginaryQuadratic.QuadraticDiscriminant

/-!
# Asymptotic density of imaginary quadratic fields ordered by discriminant

This module proves unconditionally (`0` `sorry`) that the number `(imagQuadRadicands X).card` of
imaginary quadratic fields `ℚ(√d)` (`d < 0` squarefree) with `|disc(ℚ(√d))| ≤ X` satisfies the
classical asymptotic formula

`|((imagQuadRadicands X).card : ℝ) - (3 / π ^ 2) * (X : ℝ)| ≤ 16 * √(X : ℝ) + 16`

and hence `((imagQuadRadicands X).card : ℝ) / (X : ℝ) → 3 / π ^ 2` as `X → ∞`. Consequently, for
every finite commutative group `H`, `Tendsto (imagQuadSurjMoment H) atTop (𝓝 1)` holds if and only
if the unnormalized total surjection count across `d ∈ imagQuadRadicands X` is asymptotic to
`(3 / π ^ 2) * X`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### Square-factor Möbius indicator identity -/

/-- Largest integer `s` whose square divides `n` (`n ≥ 1`), defined via prime factorizations. -/
private noncomputable def sqRootPart (n : ℕ) : ℕ :=
  n.factorization.prod fun p k => p ^ (k / 2)

private theorem sqRootPart_pos {n : ℕ} (hn : n ≠ 0) : 0 < sqRootPart n := by
  have _ := hn
  unfold sqRootPart
  rw [Finsupp.prod]
  refine Finset.prod_pos fun p hp => ?_
  have hp_prime : p.Prime := by
    by_contra hnp
    exact (Finsupp.mem_support_iff.mp hp) (Nat.factorization_eq_zero_of_not_prime n hnp)
  exact pow_pos hp_prime.pos _

private theorem sq_dvd_iff_dvd_sqRootPart {n a : ℕ} (hn : n ≠ 0) (ha : a ≠ 0) :
    a ^ 2 ∣ n ↔ a ∣ sqRootPart n := by
  have hs_ne : sqRootPart n ≠ 0 := (sqRootPart_pos hn).ne'
  have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [← Nat.factorization_le_iff_dvd ha2_ne hn, ← Nat.factorization_le_iff_dvd ha hs_ne]
  have hfac_s : (sqRootPart n).factorization = n.factorization.mapRange (· / 2) (by simp) := by
    ext p
    unfold sqRootPart
    by_cases hp : p.Prime
    · rw [Finsupp.mapRange_apply, Finsupp.prod]
      rw [Nat.factorization_prod fun q hq => by
        have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 => by
          subst h0; simp at hq
        exact (pow_pos hq_pos _).ne']
      simp only [Finsupp.finsetSum_apply]
      by_cases hmem : p ∈ n.factorization.support
      · rw [Finset.sum_eq_single p]
        · rw [hp.factorization_pow, Finsupp.single_eq_same]
        · intro q hq hqp
          have hq_prime : q.Prime := by
            by_contra hnp
            exact (Finsupp.mem_support_iff.mp hq) (Nat.factorization_eq_zero_of_not_prime n hnp)
          rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [Finset.sum_eq_zero]
        · have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hmem
          simp [h0]
        · intro q hq
          have hqp : q ≠ p := fun heq => hmem (heq ▸ hq)
          have hq_prime : q.Prime := by
            by_contra hnp
            exact (Finsupp.mem_support_iff.mp hq) (Nat.factorization_eq_zero_of_not_prime n hnp)
          rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    · rw [Finsupp.mapRange_apply, Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime n hp]
  rw [Nat.factorization_pow, hfac_s]
  constructor
  · intro h p
    have hp := h p
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply] at hp ⊢
    omega
  · intro h p
    have hp := h p
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.mapRange_apply] at hp ⊢
    omega

private theorem squarefree_iff_sqRootPart_eq_one {n : ℕ} (hn : n ≠ 0) :
    Squarefree n ↔ sqRootPart n = 1 := by
  constructor
  · intro hsf
    have h1 : ∀ a : ℕ, a ∣ sqRootPart n → a = 1 := by
      intro a ha
      have ha0 : a ≠ 0 := fun h0 => by
        subst h0
        exact (sqRootPart_pos hn).ne' (zero_dvd_iff.mp ha)
      have ha2 : a * a ∣ n := by
        rw [← sq]
        exact (sq_dvd_iff_dvd_sqRootPart hn ha0).mpr ha
      exact Nat.isUnit_iff.mp (hsf a ha2)
    exact h1 (sqRootPart n) dvd_rfl
  · intro hs1
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp_dvd : p ∣ sqRootPart n :=
      (sq_dvd_iff_dvd_sqRootPart hn hp.ne_zero).mp (by rwa [sq])
    rw [hs1] at hp_dvd
    exact hp.not_dvd_one hp_dvd

/-- Classical Möbius squarefree indicator: for `n ≥ 1`, `∑_{a : a^2 ∣ n} μ(a)` equals `1` if `n`
is squarefree and `0` otherwise. -/
private theorem sum_moebius_sq_dvd {n : ℕ} (hn : 1 ≤ n) :
    (∑ a ∈ (Finset.Icc 1 n).filter (fun a => a ^ 2 ∣ n), (μ a : ℤ)) =
      if Squarefree n then 1 else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hs_pos : 0 < sqRootPart n := sqRootPart_pos hn0
  have hset_eq :
      (Finset.Icc 1 n).filter (fun a => a ^ 2 ∣ n) = (sqRootPart n).divisors := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨ha1, _⟩, hdvd⟩
      exact ⟨(sq_dvd_iff_dvd_sqRootPart hn0 (by omega)).mp hdvd, hs_pos.ne'⟩
    · rintro ⟨hdvd, _⟩
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hdvd hs_pos
      have ha2_dvd : a ^ 2 ∣ n := (sq_dvd_iff_dvd_sqRootPart hn0 ha_pos.ne').mpr hdvd
      have ha2_le : a ^ 2 ≤ n := Nat.le_of_dvd (by omega) ha2_dvd
      have ha_le : a ≤ n := (Nat.le_self_pow (by norm_num : 2 ≠ 0) a).trans ha2_le
      exact ⟨⟨ha_pos, ha_le⟩, ha2_dvd⟩
  rw [hset_eq]
  have hconv : (∑ a ∈ (sqRootPart n).divisors, (μ a : ℤ)) =
      ((μ * ζ : ArithmeticFunction ℤ) (sqRootPart n)) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
  rw [hconv, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  by_cases hsf : Squarefree n
  · simp [hsf, (squarefree_iff_sqRootPart_eq_one hn0).mp hsf]
  · have hne : sqRootPart n ≠ 1 := fun h1 => hsf ((squarefree_iff_sqRootPart_eq_one hn0).mpr h1)
    simp [hsf, hne]

/-! ### Odd Basel and odd Möbius Dirichlet series at `s = 2` -/

/-- Partial sum `∑_{1 ≤ a ≤ M, a odd} μ(a) / a^2`. -/
private noncomputable def oddMoebiusPartial (M : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 M).filter (fun a => a % 2 = 1), ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2

/-- Partial sum `∑_{1 ≤ b ≤ M, b odd} 1 / b^2`. -/
private noncomputable def oddZetaPartial (M : ℕ) : ℝ :=
  ∑ b ∈ (Finset.Icc 1 M).filter (fun b => b % 2 = 1), (1 : ℝ) / (b : ℝ) ^ 2

private theorem sum_inv_sq_Icc_sub_le {K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) :
    (∑ a ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (a : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hKM
  have hstrong : ∀ s : ℕ,
      (∑ a ∈ Finset.Icc (K + 1) (K + s), (1 : ℝ) / (a : ℝ) ^ 2) ≤
        1 / (K : ℝ) - 1 / ((K + s : ℕ) : ℝ) := by
    intro s
    induction s with
    | zero =>
      have hempty : Finset.Icc (K + 1) (K + 0) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty, Nat.add_zero, sub_self]
    | succ s ihs =>
      have hsp : Finset.Icc (K + 1) (K + (s + 1)) =
          insert (K + s + 1) (Finset.Icc (K + 1) (K + s)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have ha : (0 : ℝ) < ((K + s : ℕ) : ℝ) := by
        have : 0 < K + s := by omega
        exact_mod_cast this
      have hb : (0 : ℝ) < ((K + s + 1 : ℕ) : ℝ) := by
        have : 0 < K + s + 1 := by omega
        exact_mod_cast this
      have hle : ((K + s : ℕ) : ℝ) * ((K + s + 1 : ℕ) : ℝ) ≤ ((K + s + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : ((K + s : ℕ) : ℝ) ≤ ((K + s + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show K + s ≤ K + s + 1 by omega)
        nlinarith
      have hdiff : 1 / ((K + s : ℕ) : ℝ) - 1 / ((K + s + 1 : ℕ) : ℝ) =
          1 / (((K + s : ℕ) : ℝ) * ((K + s + 1 : ℕ) : ℝ)) := by
        have hsub : ((K + s + 1 : ℕ) : ℝ) - ((K + s : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
        have ha0 := ha.ne'
        have hb0 := hb.ne'
        field_simp [ha0, hb0]
        exact hsub
      have hstep : 1 / ((K + s + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / ((K + s : ℕ) : ℝ) - 1 / ((K + s + 1 : ℕ) : ℝ) := by
        rw [hdiff]; exact one_div_le_one_div_of_le (mul_pos ha hb) hle
      have hEq : ((K + (s + 1) : ℕ) : ℝ) = ((K + s + 1 : ℕ) : ℝ) := rfl
      rw [hEq]
      linarith
  have hfin := hstrong t
  have hpos : (0 : ℝ) ≤ 1 / ((K + t : ℕ) : ℝ) := by positivity
  linarith

private theorem summable_oddMoebiusTerm :
    Summable (fun a : ℕ => if 1 ≤ a ∧ a % 2 = 1 then ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2 else 0) := by
  have hzeta : Summable (fun a : ℕ => (1 : ℝ) / (a : ℝ) ^ 2) := hasSum_zeta_two.summable
  refine Summable.of_norm_bounded hzeta fun a => ?_
  split_ifs with ha
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (a : ℝ))]
    have hmu : |((μ a : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
    exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
  · rw [norm_zero]
    positivity

private theorem summable_oddZetaTerm :
    Summable (fun b : ℕ => if 1 ≤ b ∧ b % 2 = 1 then (1 : ℝ) / (b : ℝ) ^ 2 else 0) := by
  have hzeta : Summable (fun b : ℕ => (1 : ℝ) / (b : ℝ) ^ 2) := hasSum_zeta_two.summable
  refine Summable.of_norm_bounded hzeta fun b => ?_
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · rw [norm_zero]; positivity

private theorem tendsto_oddMoebiusPartial :
    Tendsto oddMoebiusPartial atTop
      (𝓝 (∑' a : ℕ, if 1 ≤ a ∧ a % 2 = 1 then ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2 else 0)) := by
  have h := summable_oddMoebiusTerm.hasSum.tendsto_sum_nat
  have heq : (fun M : ℕ =>
      ∑ a ∈ Finset.range (M + 1),
        (if 1 ≤ a ∧ a % 2 = 1 then ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2 else 0)) =
      oddMoebiusPartial := by
    funext M
    unfold oddMoebiusPartial
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun a _ => rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← heq]
  exact h.comp (tendsto_add_atTop_nat 1)

private theorem tendsto_oddZetaPartial :
    Tendsto oddZetaPartial atTop (𝓝 (Real.pi ^ 2 / 8)) := by
  -- First show `oddZetaPartial` converges to `tsum`
  have hconv : Tendsto oddZetaPartial atTop
      (𝓝 (∑' b : ℕ, if 1 ≤ b ∧ b % 2 = 1 then (1 : ℝ) / (b : ℝ) ^ 2 else 0)) := by
    have h := summable_oddZetaTerm.hasSum.tendsto_sum_nat
    have heq : (fun M : ℕ =>
        ∑ b ∈ Finset.range (M + 1),
          (if 1 ≤ b ∧ b % 2 = 1 then (1 : ℝ) / (b : ℝ) ^ 2 else 0)) =
        oddZetaPartial := by
      funext M
      unfold oddZetaPartial
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun b _ => rfl
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← heq]
    exact h.comp (tendsto_add_atTop_nat 1)
  -- Identify the limit along the subsequence `M ↦ 2 * M` via `hasSum_zeta_two`
  have hzeta : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := hasSum_zeta_two.tendsto_sum_nat
  have hIcc_zeta : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have heq : (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2) =
        fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
      funext N
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun a _ b _ h => by omega)
        (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by have := Finset.mem_Icc.mp hm; omega⟩)
        (fun _ _ => rfl)
    rw [← heq]
    exact hzeta.comp (tendsto_add_atTop_nat 1)
  have hsplit_2M : ∀ M : ℕ,
      (∑ k ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (k : ℝ) ^ 2) =
        oddZetaPartial (2 * M) +
          (1 / 4 : ℝ) * (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2) := by
    intro M
    unfold oddZetaPartial
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * M))
      (fun k => k % 2 = 1) (fun k => (1 : ℝ) / (k : ℝ) ^ 2)).symm
    rw [hpart]
    congr 1
    have heven : (∑ k ∈ (Finset.Icc 1 (2 * M)).filter (fun k => ¬ (k % 2 = 1)),
        (1 : ℝ) / (k : ℝ) ^ 2) =
        ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((2 * m : ℕ) : ℝ) ^ 2 := by
      refine (Finset.sum_bij (fun m _ => 2 * m)
        (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨by have := Finset.mem_Icc.mp hm; omega,
           by have := Finset.mem_Icc.mp hm; omega⟩, by omega⟩)
        (fun a _ b _ h => by omega)
        (fun k hk => by
          obtain ⟨hkI, hke⟩ := Finset.mem_filter.mp hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hkI
          exact ⟨k / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ => rfl)).symm
    rw [heven, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  have hsub_conv : Tendsto (fun M : ℕ => oddZetaPartial (2 * M)) atTop
      (𝓝 (∑' b : ℕ, if 1 ≤ b ∧ b % 2 = 1 then (1 : ℝ) / (b : ℝ) ^ 2 else 0)) :=
    hconv.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hsub_val : Tendsto (fun M : ℕ => oddZetaPartial (2 * M)) atTop
      (𝓝 (Real.pi ^ 2 / 6 - (1 / 4 : ℝ) * (Real.pi ^ 2 / 6))) := by
    have heq : (fun M : ℕ => oddZetaPartial (2 * M)) =
        fun M : ℕ => (∑ k ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (k : ℝ) ^ 2) -
          (1 / 4 : ℝ) * (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2) := by
      funext M; linarith [hsplit_2M M]
    rw [heq]
    exact (hIcc_zeta.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).sub
      (hIcc_zeta.const_mul (1 / 4 : ℝ))
  have hlim_eq :
      (∑' b : ℕ, if 1 ≤ b ∧ b % 2 = 1 then (1 : ℝ) / (b : ℝ) ^ 2 else 0) =
        Real.pi ^ 2 / 8 := by
    have huniq := tendsto_nhds_unique hsub_conv hsub_val
    linarith
  rwa [hlim_eq] at hconv

private theorem tsum_oddMoebius_eq :
    (∑' a : ℕ, if 1 ≤ a ∧ a % 2 = 1 then ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2 else 0) =
      8 / Real.pi ^ 2 := by
  set L := ∑' a : ℕ, if 1 ≤ a ∧ a % 2 = 1 then ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2 else 0
  -- Finite Dirichlet convolution estimate: `|oddMoebiusPartial M * oddZetaPartial M - 1| → 0`
  have hprod_bound : ∀ M : ℕ, 4 ≤ M →
      |oddMoebiusPartial M * oddZetaPartial M - 1| ≤
        2 * (1 / (Nat.sqrt M : ℝ)) * (2 : ℝ) := by
    intro M hM
    let S := (Finset.Icc 1 M).filter (fun a => a % 2 = 1)
    let P := S ×ˢ S
    have hmul : oddMoebiusPartial M * oddZetaPartial M =
        ∑ p ∈ P, ((μ p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2 := by
      unfold oddMoebiusPartial oddZetaPartial
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast
      ring
    -- Split `P` into `p.1 * p.2 ≤ M` and `M < p.1 * p.2`
    have hpart := (Finset.sum_filter_add_sum_filter_not P
      (fun p => p.1 * p.2 ≤ M)
      (fun p => ((μ p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2)).symm
    rw [hmul, hpart]
    -- Show the `p.1 * p.2 ≤ M` sum equals `1`!
    have hmain : (∑ p ∈ P.filter (fun p => p.1 * p.2 ≤ M),
        ((μ p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2) = 1 := by
      -- Group fiberwise by `n = p.1 * p.2 ∈ S`
      have hmaps : ∀ p ∈ P.filter (fun p => p.1 * p.2 ≤ M), p.1 * p.2 ∈ S := by
        intro p hp
        obtain ⟨hpP, hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
        obtain ⟨h1I, h1o⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2I, h2o⟩ := Finset.mem_filter.mp h2
        have hpos : 1 ≤ p.1 * p.2 :=
          Nat.mul_pos (Finset.mem_Icc.mp h1I).1 (Finset.mem_Icc.mp h2I).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, ?_⟩
        rw [Nat.mul_mod, h1o, h2o]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib_eq : ∀ n ∈ S,
          (∑ p ∈ (P.filter (fun p => p.1 * p.2 ≤ M)).filter (fun p => p.1 * p.2 = n),
            ((μ p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2) =
          if n = 1 then 1 else 0 := by
        intro n hnS
        obtain ⟨hnI, hno⟩ := Finset.mem_filter.mp hnS
        obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hnI
        have hset : (P.filter (fun p => p.1 * p.2 ≤ M)).filter (fun p => p.1 * p.2 = n) =
            Nat.divisorsAntidiagonal n := by
          ext ⟨a, b⟩
          rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
          constructor
          · rintro ⟨⟨_, _⟩, hab⟩
            exact ⟨hab, by omega⟩
          · rintro ⟨hab, _⟩
            have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hab; omega
            have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hab; omega
            have ha_le : a ≤ n := hab ▸ Nat.le_mul_of_pos_right a hb_pos
            have hb_le : b ≤ n := hab ▸ Nat.le_mul_of_pos_left b ha_pos
            have hao : a % 2 = 1 := by
              rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
              · exfalso
                have : (a * b) % 2 = 0 := by rw [Nat.mul_mod, ha0, zero_mul, Nat.zero_mod]
                rw [hab] at this; omega
              · exact ha1
            have hbo : b % 2 = 1 := by
              rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
              · exfalso
                have : (a * b) % 2 = 0 := by rw [Nat.mul_mod, hb0, mul_zero, Nat.zero_mod]
                rw [hab] at this; omega
              · exact hb1
            have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le.trans hnM⟩, hao⟩
            have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_pos, hb_le.trans hnM⟩, hbo⟩
            exact ⟨⟨Finset.mem_product.mpr ⟨haS, hbS⟩, hab ▸ hnM⟩, hab⟩
        rw [hset]
        have hrew : (∑ p ∈ Nat.divisorsAntidiagonal n,
            ((μ p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2) =
            ((∑ a ∈ n.divisors, (μ a : ℤ) : ℤ) : ℝ) / (n : ℝ) ^ 2 := by
          rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_bij (fun p _ => p.1)
            (fun p hp => Nat.fst_mem_divisors_of_mem_antidiagonal hp)
            (fun p₁ hp₁ p₂ hp₂ h1 => by
              have e1 := (Nat.mem_divisorsAntidiagonal.mp hp₁).1
              have e2 := (Nat.mem_divisorsAntidiagonal.mp hp₂).1
              have hp1_pos : 0 < p₁.1 := Nat.pos_of_ne_zero fun h0 => by
                rw [h0, zero_mul] at e1; omega
              ext
              · exact h1
              · have heq_prod : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
                  calc p₁.1 * p₁.2 = n := e1
                    _ = p₂.1 * p₂.2 := e2.symm
                    _ = p₁.1 * p₂.2 := by rw [h1]
                exact Nat.eq_of_mul_eq_mul_left hp1_pos heq_prod)
            (fun a ha => ⟨(a, n / a), Nat.mem_divisorsAntidiagonal.mpr
              ⟨Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1, by omega⟩, rfl⟩)
            (fun p hp => by rw [(Nat.mem_divisorsAntidiagonal.mp hp).1])
        rw [hrew]
        have hconv_n : (∑ a ∈ n.divisors, (μ a : ℤ)) =
            ((μ * ζ : ArithmeticFunction ℤ) n) := by
          rw [ArithmeticFunction.coe_mul_zeta_apply]
        rw [hconv_n, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
        split_ifs with h1
        · subst h1; norm_num
        · simp
      rw [Finset.sum_congr rfl hfib_eq]
      have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      rw [Finset.sum_ite_eq' S 1 (fun _ => (1 : ℝ))]
      simp [h1S]
    rw [hmain, add_sub_cancel_left]
    -- Bound the tail `M < p.1 * p.2`
    let K := Nat.sqrt M
    have hK1 : 1 ≤ K := (Nat.le_sqrt).mpr (by omega : 1 * 1 ≤ M)
    have hKM : K ≤ M := Nat.sqrt_le_self M
    have htail_sub : P.filter (fun p => ¬ (p.1 * p.2 ≤ M)) ⊆
        (Finset.Icc (K + 1) M ×ˢ Finset.Icc 1 M) ∪
          (Finset.Icc 1 M ×ˢ Finset.Icc (K + 1) M) := by
      intro ⟨a, b⟩ hp
      obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
      obtain ⟨haS, hbS⟩ := Finset.mem_product.mp hpP
      have haI := (Finset.mem_filter.mp haS).1
      have hbI := (Finset.mem_filter.mp hbS).1
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
      by_contra hboth
      push Not at hboth
      have haK : a ≤ K := by
        by_contra h; exact (hboth.1 (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp haI).2⟩)) hbI
      have hbK : b ≤ K := by
        by_contra h; exact (hboth.2 haI) (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hbI).2⟩)
      have hab_le : a * b ≤ K * K := Nat.mul_le_mul haK hbK
      exact hgt (hab_le.trans (Nat.sqrt_le M))
    have hall_full : (∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ) ^ 2) ≤ 2 := by
      have hsp : Finset.Icc 1 M = insert 1 (Finset.Icc (1 + 1) M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      have htail1 := sum_inv_sq_Icc_sub_le (K := 1) (M := M) le_rfl (by omega)
      norm_num at htail1 ⊢
      linarith
    have htailK := sum_inv_sq_Icc_sub_le hK1 hKM
    have hunion_le :
        (∑ p ∈ (Finset.Icc (K + 1) M ×ˢ Finset.Icc 1 M) ∪
            (Finset.Icc 1 M ×ˢ Finset.Icc (K + 1) M),
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) ≤
          (∑ p ∈ Finset.Icc (K + 1) M ×ˢ Finset.Icc 1 M,
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) +
          (∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc (K + 1) M,
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) := by
      have h := Finset.sum_union_inter
        (s₁ := Finset.Icc (K + 1) M ×ˢ Finset.Icc 1 M)
        (s₂ := Finset.Icc 1 M ×ˢ Finset.Icc (K + 1) M)
        (f := fun p : ℕ × ℕ => ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2))
      have hinter_nn : 0 ≤ ∑ p ∈ (Finset.Icc (K + 1) M ×ˢ Finset.Icc 1 M) ∩
          (Finset.Icc 1 M ×ˢ Finset.Icc (K + 1) M),
          ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    calc |∑ p ∈ P.filter (fun p => ¬ (p.1 * p.2 ≤ M)),
            ((μ p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2|
        ≤ ∑ p ∈ P.filter (fun p => ¬ (p.1 * p.2 ≤ M)),
            |((μ p.1 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P.filter (fun p => ¬ (p.1 * p.2 ≤ M)),
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_div, abs_of_nonneg (sq_nonneg ((p.1 * p.2 : ℕ) : ℝ))]
          have hmu : |((μ p.1 : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1)
          have hden : ((p.1 * p.2 : ℕ) : ℝ) ^ 2 = (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 := by
            push_cast; ring
          rw [hden]
          calc |((μ p.1 : ℤ) : ℝ)| / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)
              ≤ 1 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) :=
                div_le_div_of_nonneg_right hmu (by positivity)
            _ = (1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2) := by ring
      _ ≤ ∑ p ∈ (Finset.Icc (K + 1) M ×ˢ Finset.Icc 1 M) ∪
            (Finset.Icc 1 M ×ˢ Finset.Icc (K + 1) M),
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg htail_sub fun _ _ _ => by positivity
      _ ≤ (∑ p ∈ Finset.Icc (K + 1) M ×ˢ Finset.Icc 1 M,
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) +
          (∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc (K + 1) M,
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) := hunion_le
      _ = 2 * (∑ a ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (a : ℝ) ^ 2) *
            (∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ) ^ 2) := by
          have hp1 : (∑ p ∈ Finset.Icc (K + 1) M ×ˢ Finset.Icc 1 M,
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) =
              (∑ a ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (a : ℝ) ^ 2) *
                (∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ) ^ 2) := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
          have hp2 : (∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc (K + 1) M,
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) =
              (∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ) ^ 2) *
                (∑ a ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (a : ℝ) ^ 2) := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
          rw [hp1, hp2]; ring
      _ ≤ 2 * (1 / (K : ℝ)) * 2 := by
          have h1_nn : 0 ≤ ∑ a ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (a : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h2_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 M, (1 : ℝ) / (b : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          nlinarith
  -- Pass to `M → ∞`: `L * (π^2 / 8) = 1`
  have hprod_lim : Tendsto (fun M : ℕ => oddMoebiusPartial M * oddZetaPartial M)
      atTop (𝓝 (L * (Real.pi ^ 2 / 8))) :=
    tendsto_oddMoebiusPartial.mul tendsto_oddZetaPartial
  have hsqrt_tendsto : Tendsto (fun M : ℕ => 2 * (1 / (Nat.sqrt M : ℝ)) * (2 : ℝ))
      atTop (𝓝 0) := by
    have hnat : Tendsto Nat.sqrt atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b * b, fun n hn => ?_⟩
      exact (Nat.le_sqrt).mpr hn
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using ((hinv.comp hnat).const_mul (2 : ℝ)).mul_const (2 : ℝ)
  have hprod_one : Tendsto (fun M : ℕ => oddMoebiusPartial M * oddZetaPartial M)
      atTop (𝓝 (1 : ℝ)) := by
    rw [← sub_zero (1 : ℝ)]
    have hsub_zero : Tendsto (fun M : ℕ => oddMoebiusPartial M * oddZetaPartial M - 1)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hsqrt_tendsto
      filter_upwards [Filter.eventually_ge_atTop 4] with M hM
      rw [Real.norm_eq_abs]
      exact hprod_bound M hM
    simpa using hsub_zero.add_const (1 : ℝ)
  have hmul_eq : L * (Real.pi ^ 2 / 8) = 1 := tendsto_nhds_unique hprod_lim hprod_one
  have hpi_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  apply mul_right_cancel₀ (show Real.pi ^ 2 / 8 ≠ 0 by positivity)
  rw [hmul_eq]
  field_simp [hpi_ne]

/-- Uniform finite truncation bound for the odd Möbius series: for all `K ≥ 1`,
`|oddMoebiusPartial K - 8 / π^2| ≤ 1 / K`. -/
private theorem abs_oddMoebiusPartial_sub_le {K : ℕ} (hK : 1 ≤ K) :
    |oddMoebiusPartial K - 8 / Real.pi ^ 2| ≤ 1 / (K : ℝ) := by
  have hbound_M : ∀ M : ℕ, K ≤ M →
      |oddMoebiusPartial K - oddMoebiusPartial M| ≤ 1 / (K : ℝ) := by
    intro M hKM
    unfold oddMoebiusPartial
    have hsub : (Finset.Icc 1 K).filter (fun a => a % 2 = 1) ⊆
        (Finset.Icc 1 M).filter (fun a => a % 2 = 1) := by
      intro a ha
      obtain ⟨haI, hao⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp haI).1, (Finset.mem_Icc.mp haI).2.trans hKM⟩, hao⟩
    have hdiff_eq :
        (∑ a ∈ (Finset.Icc 1 M).filter (fun a => a % 2 = 1), ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2) -
          (∑ a ∈ (Finset.Icc 1 K).filter (fun a => a % 2 = 1), ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2) =
        ∑ a ∈ ((Finset.Icc 1 M).filter (fun a => a % 2 = 1)) \
          ((Finset.Icc 1 K).filter (fun a => a % 2 = 1)),
          ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2 := by
      linarith [Finset.sum_sdiff hsub (f := fun a => ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2)]
    rw [abs_sub_comm, hdiff_eq]
    have hsdiff_sub :
        ((Finset.Icc 1 M).filter (fun a => a % 2 = 1)) \
          ((Finset.Icc 1 K).filter (fun a => a % 2 = 1)) ⊆
        Finset.Icc (K + 1) M := by
      intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      omega
    calc |∑ a ∈ ((Finset.Icc 1 M).filter (fun a => a % 2 = 1)) \
            ((Finset.Icc 1 K).filter (fun a => a % 2 = 1)),
            ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2|
        ≤ ∑ a ∈ ((Finset.Icc 1 M).filter (fun a => a % 2 = 1)) \
            ((Finset.Icc 1 K).filter (fun a => a % 2 = 1)),
            |((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ ((Finset.Icc 1 M).filter (fun a => a % 2 = 1)) \
            ((Finset.Icc 1 K).filter (fun a => a % 2 = 1)),
            (1 : ℝ) / (a : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_div, abs_of_nonneg (sq_nonneg (a : ℝ))]
          have hmu : |((μ a : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
          exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
      _ ≤ ∑ a ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (a : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun _ _ _ => by positivity
      _ ≤ 1 / (K : ℝ) := sum_inv_sq_Icc_sub_le hK hKM
  have htend : Tendsto (fun M : ℕ => |oddMoebiusPartial K - oddMoebiusPartial M|)
      atTop (𝓝 |oddMoebiusPartial K - 8 / Real.pi ^ 2|) := by
    have h1 := tendsto_oddMoebiusPartial
    rw [tsum_oddMoebius_eq] at h1
    exact (tendsto_const_nhds.sub h1).abs
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨K, hbound_M⟩)
/-! ### Squarefree counting in odd residue classes modulo `4` -/

/-- Number of positive squarefree integers `n ≤ Y` with `n % 4 = r`. -/
private noncomputable def sqfreeMod4 (r Y : ℕ) : ℕ :=
  ((Finset.Icc 1 Y).filter fun n => Squarefree n ∧ n % 4 = r).card

/-- Count of integers `1 ≤ b ≤ M` in a fixed residue class `r < 4` differs from `M / 4` by at most
`1`. -/
private theorem abs_card_mod4_sub_le (r M : ℕ) (hr : r < 4) :
    |(((Finset.Icc 1 M).filter (fun b => b % 4 = r)).card : ℝ) - (M : ℝ) / 4| ≤ 1 := by
  -- Prove by induction on `M` in steps of `4`!
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hM : M < 4
    · have hcard_le : ((Finset.Icc 1 M).filter (fun b => b % 4 = r)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        obtain ⟨haI, har⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbI, hbr⟩ := Finset.mem_filter.mp hb
        have := Finset.mem_Icc.mp haI
        have := Finset.mem_Icc.mp hbI
        omega
      have h0 : (0 : ℝ) ≤ (((Finset.Icc 1 M).filter (fun b => b % 4 = r)).card : ℝ) :=
        Nat.cast_nonneg _
      have h1 : (((Finset.Icc 1 M).filter (fun b => b % 4 = r)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard_le
      have hM_le : (M : ℝ) / 4 ≤ 1 := by
        have : (M : ℝ) ≤ 4 := by exact_mod_cast hM.le
        linarith
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) / 4 := by positivity
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · have hM4 : 4 ≤ M := by omega
      have hlt : M - 4 < M := by omega
      have hprev := ih (M - 4) hlt
      -- Split `Icc 1 M = Icc 1 (M - 4) ∪ Icc (M - 3) M`
      have hsplit : Finset.Icc 1 M = Finset.Icc 1 (M - 4) ∪ Finset.Icc (M - 3) M := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (M - 4)) (Finset.Icc (M - 3) M) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have := Finset.mem_Icc.mp hx1
        have := Finset.mem_Icc.mp hx2
        omega
      have hblock_one : ((Finset.Icc (M - 3) M).filter (fun b => b % 4 = r)).card = 1 := by
        -- Among the 4 consecutive integers `M - 3, M - 2, M - 1, M`, exactly one has `% 4 = r`
        let b₀ : ℕ := (M - 3) + ((r + 4 - (M - 3) % 4) % 4)
        have heq_set : (Finset.Icc (M - 3) M).filter (fun b => b % 4 = r) = {b₀} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, b₀]
          omega
        rw [heq_set, Finset.card_singleton]
      have hcard_add : ((Finset.Icc 1 M).filter (fun b => b % 4 = r)).card =
          ((Finset.Icc 1 (M - 4)).filter (fun b => b % 4 = r)).card + 1 := by
        rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), hblock_one]
      have hM_sub : ((M : ℝ) / 4) = (((M - 4 : ℕ) : ℝ) / 4) + 1 := by
        have : (M : ℝ) = ((M - 4 : ℕ) : ℝ) + 4 := by exact_mod_cast (by omega : M = (M - 4) + 4)
        linarith
      rw [hcard_add, Nat.cast_add, Nat.cast_one, hM_sub, add_sub_add_right_eq_sub]
      exact hprev

/-- Uniform asymptotic for squarefree integers `n ≤ Y` in an odd residue class `r ∈ {1, 3}` modulo
`4`: `|sqfreeMod4 r Y - (2 / π^2) * Y| ≤ 3 * √Y + 1`. -/
private theorem abs_sqfreeMod4_sub_le {r : ℕ} (hr_odd : r % 2 = 1) (hr_lt : r < 4) (Y : ℕ) :
    |((sqfreeMod4 r Y : ℕ) : ℝ) - (2 / Real.pi ^ 2) * (Y : ℝ)| ≤
      3 * Real.sqrt (Y : ℝ) + 1 := by
  by_cases hY0 : Y = 0
  · subst hY0
    have h0 : sqfreeMod4 r 0 = 0 := by simp [sqfreeMod4]
    simp [h0]
  have hY1 : 1 ≤ Y := Nat.pos_of_ne_zero hY0
  let K := Nat.sqrt Y
  have hK1 : 1 ≤ K := (Nat.le_sqrt).mpr (by omega)
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg K) (Nat.cast_nonneg Y), sq]
    exact_mod_cast Nat.sqrt_le Y
  have hsqrt_lt_K1 : Real.sqrt (Y : ℝ) < ((K + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_lt' (by positivity), sq]
    exact_mod_cast Nat.lt_succ_sqrt Y
  -- Express `sqfreeMod4 r Y` as a double sum over odd `1 ≤ a ≤ K` and `1 ≤ b ≤ Y / a^2` with `b % 4 = r`
  let Aset := (Finset.Icc 1 K).filter (fun a => a % 2 = 1)
  let Bset (a : ℕ) := (Finset.Icc 1 (Y / a ^ 2)).filter (fun b => b % 4 = r)
  have hdouble_int : ((sqfreeMod4 r Y : ℕ) : ℤ) =
      ∑ a ∈ Aset, (μ a : ℤ) * ((Bset a).card : ℤ) := by
    let Nset := (Finset.Icc 1 Y).filter (fun n => n % 4 = r)
    have h1 : ((sqfreeMod4 r Y : ℕ) : ℤ) =
        ∑ n ∈ Nset, if Squarefree n then (1 : ℤ) else 0 := by
      unfold sqfreeMod4
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext n
      simp only [Nset, Finset.mem_filter]
      tauto
    rw [h1]
    have h2 : ∀ n ∈ Nset,
        (if Squarefree n then (1 : ℤ) else 0) =
          ∑ a ∈ Aset, if a ^ 2 ∣ n then (μ a : ℤ) else 0 := by
      intro n hnN
      obtain ⟨hnI, hnr⟩ := Finset.mem_filter.mp hnN
      obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hnI
      rw [← sum_moebius_sq_dvd hn1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun a _ => rfl
      ext a
      simp only [Aset, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨ha1, _⟩, hdvd⟩
        have ha2_le : a ^ 2 ≤ Y := (Nat.le_of_dvd (by omega) hdvd).trans hnY
        have haK : a ≤ K := (Nat.le_sqrt).mpr (by simpa [sq] using ha2_le)
        have hao : a % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
          · exfalso
            obtain ⟨q, hq⟩ := hdvd
            have : n % 2 = 0 := by
              rw [hq, sq, mul_assoc, Nat.mul_mod, ha0, zero_mul, Nat.zero_mod]
            omega
          · exact ha1
        exact ⟨⟨⟨ha1, haK⟩, hao⟩, hdvd⟩
      · rintro ⟨⟨⟨ha1, haK⟩, _⟩, hdvd⟩
        have ha2_le : a ^ 2 ≤ n := Nat.le_of_dvd (by omega) hdvd
        have ha_le : a ≤ n := (Nat.le_self_pow (by norm_num : 2 ≠ 0) a).trans ha2_le
        exact ⟨⟨ha1, ha_le⟩, hdvd⟩
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a haA => ?_
    obtain ⟨haI, hao⟩ := Finset.mem_filter.mp haA
    obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp haI
    have ha2_pos : 0 < a ^ 2 := pow_pos (by omega) 2
    have ha2_mod4 : a ^ 2 % 4 = 1 := by
      have : a % 4 = 1 ∨ a % 4 = 3 := by omega
      rcases this with h | h <;> (rw [sq, Nat.mul_mod, h])
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_comm _ (μ a : ℤ)]
    congr 2
    refine Finset.card_bij (fun n _ => n / a ^ 2)
      (fun n hn => by
        obtain ⟨hnN, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnI, hnr⟩ := Finset.mem_filter.mp hnN
        obtain ⟨hn1, hnY⟩ := Finset.mem_Icc.mp hnI
        obtain ⟨b, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left b ha2_pos]
        have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hn1
        have hbY : b ≤ Y / a ^ 2 := (Nat.le_div_iff_mul_le ha2_pos).mpr (by rwa [mul_comm])
        have hbr : b % 4 = r := by
          rw [Nat.mul_mod, ha2_mod4, one_mul, Nat.mod_mod] at hnr
          exact hnr
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hbY⟩, hbr⟩)
      (fun n₁ hn₁ n₂ hn₂ heq => by
        obtain ⟨_, hd₁⟩ := Finset.mem_filter.mp hn₁
        obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp hn₂
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq])
      (fun b hb => by
        obtain ⟨hbI, hbr⟩ := Finset.mem_filter.mp hb
        obtain ⟨hb1, hbY⟩ := Finset.mem_Icc.mp hbI
        refine ⟨a ^ 2 * b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.mul_pos ha2_pos hb1, ?_⟩, ?_⟩, dvd_mul_right _ _⟩,
          Nat.mul_div_cancel_left b ha2_pos⟩
        · rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha2_pos).mp hbY
        · rw [Nat.mul_mod, ha2_mod4, one_mul, Nat.mod_mod, hbr])
  have hdouble_real : ((sqfreeMod4 r Y : ℕ) : ℝ) =
      ∑ a ∈ Aset, ((μ a : ℤ) : ℝ) * (((Bset a).card : ℕ) : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hdouble_int
    simpa using this
  -- Compare each `(Bset a).card` with `(Y : ℝ) / (4 * (a : ℝ) ^ 2)` (error at most `2`!)
  have hB_err : ∀ a ∈ Aset,
      |(((Bset a).card : ℕ) : ℝ) - (Y : ℝ) / (4 * (a : ℝ) ^ 2)| ≤ 2 := by
    intro a haA
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haA).1).1
    have ha2_nat_pos : 0 < a ^ 2 := pow_pos (by omega) 2
    have ha2_pos : (0 : ℝ) < (a : ℝ) ^ 2 := by exact_mod_cast ha2_nat_pos
    have h1 := abs_card_mod4_sub_le r (Y / a ^ 2) hr_lt
    have hdiv_le : (((Y / a ^ 2 : ℕ) : ℝ)) ≤ (Y : ℝ) / (a : ℝ) ^ 2 := by
      rw [le_div_iff₀ ha2_pos]
      exact_mod_cast Nat.div_mul_le_self Y (a ^ 2)
    have hdiv_gt : (Y : ℝ) / (a : ℝ) ^ 2 - 1 ≤ (((Y / a ^ 2 : ℕ) : ℝ)) := by
      rw [sub_le_iff_le_add, div_le_iff₀ ha2_pos]
      have hlt0 : Y < Y / a ^ 2 * a ^ 2 + a ^ 2 := Nat.lt_div_mul_add ha2_nat_pos
      have hlt : Y < (Y / a ^ 2 + 1) * a ^ 2 := by
        calc Y < Y / a ^ 2 * a ^ 2 + a ^ 2 := hlt0
          _ = (Y / a ^ 2 + 1) * a ^ 2 := by ring
      have hcast : (Y : ℝ) ≤ (((Y / a ^ 2 : ℕ) : ℝ) + 1) * (a : ℝ) ^ 2 := by
        exact_mod_cast hlt.le
      linarith
    have h2 : |(((Y / a ^ 2 : ℕ) : ℝ)) / 4 - (Y : ℝ) / (4 * (a : ℝ) ^ 2)| ≤ 1 / 4 := by
      have hrw : (Y : ℝ) / (4 * (a : ℝ) ^ 2) = ((Y : ℝ) / (a : ℝ) ^ 2) / 4 := by ring
      rw [hrw, abs_le]
      exact ⟨by linarith, by linarith⟩
    calc |(((Bset a).card : ℕ) : ℝ) - (Y : ℝ) / (4 * (a : ℝ) ^ 2)|
        ≤ |(((Bset a).card : ℕ) : ℝ) - (((Y / a ^ 2 : ℕ) : ℝ)) / 4| +
            |(((Y / a ^ 2 : ℕ) : ℝ)) / 4 - (Y : ℝ) / (4 * (a : ℝ) ^ 2)| :=
          abs_sub_le _ _ _
      _ ≤ 1 + 1 / 4 := add_le_add h1 h2
      _ ≤ 2 := by norm_num
  have hmain_part :
      (∑ a ∈ Aset, ((μ a : ℤ) : ℝ) * ((Y : ℝ) / (4 * (a : ℝ) ^ 2))) =
        ((Y : ℝ) / 4) * oddMoebiusPartial K := by
    unfold oddMoebiusPartial
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have herr1 : |((sqfreeMod4 r Y : ℕ) : ℝ) - ((Y : ℝ) / 4) * oddMoebiusPartial K| ≤
      2 * (K : ℝ) := by
    rw [hdouble_real, ← hmain_part, ← Finset.sum_sub_distrib]
    calc |∑ a ∈ Aset, (((μ a : ℤ) : ℝ) * (((Bset a).card : ℕ) : ℝ) -
            ((μ a : ℤ) : ℝ) * ((Y : ℝ) / (4 * (a : ℝ) ^ 2)))|
        ≤ ∑ a ∈ Aset, |((μ a : ℤ) : ℝ)| *
            |(((Bset a).card : ℕ) : ℝ) - (Y : ℝ) / (4 * (a : ℝ) ^ 2)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [← mul_sub, abs_mul]
      _ ≤ ∑ _a ∈ Aset, (1 : ℝ) * 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hmu : |((μ a : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
          exact mul_le_mul hmu (hB_err a ha) (abs_nonneg _) zero_le_one
      _ = 2 * (Aset.card : ℝ) := by simp [mul_comm]
      _ ≤ 2 * (K : ℝ) := by
          have hcard : Aset.card ≤ K :=
            (Finset.card_filter_le _ _).trans (by simp)
          have : (Aset.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard
          linarith
  have herr2 : |((Y : ℝ) / 4) * oddMoebiusPartial K - (2 / Real.pi ^ 2) * (Y : ℝ)| ≤
      Real.sqrt (Y : ℝ) := by
    have hrw : ((Y : ℝ) / 4) * oddMoebiusPartial K - (2 / Real.pi ^ 2) * (Y : ℝ) =
        ((Y : ℝ) / 4) * (oddMoebiusPartial K - 8 / Real.pi ^ 2) := by ring
    rw [hrw, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Y : ℝ) / 4)]
    have htail := abs_oddMoebiusPartial_sub_le hK1
    have hK_ge : Real.sqrt (Y : ℝ) / 2 ≤ (K : ℝ) := by
      have hK1_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by push_cast; linarith
      linarith
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr (by positivity)
    calc ((Y : ℝ) / 4) * |oddMoebiusPartial K - 8 / Real.pi ^ 2|
        ≤ ((Y : ℝ) / 4) * (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ ((Y : ℝ) / 4) * (1 / (Real.sqrt (Y : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (half_pos hsqrt_pos) hK_ge) (by positivity)
      _ = Real.sqrt (Y : ℝ) / 2 := by
          have hsqY : Real.sqrt (Y : ℝ) ^ 2 = (Y : ℝ) := Real.sq_sqrt (Nat.cast_nonneg Y)
          field_simp [hsqrt_pos.ne']
          linarith
      _ ≤ Real.sqrt (Y : ℝ) := by linarith
  calc |((sqfreeMod4 r Y : ℕ) : ℝ) - (2 / Real.pi ^ 2) * (Y : ℝ)|
      ≤ |((sqfreeMod4 r Y : ℕ) : ℝ) - ((Y : ℝ) / 4) * oddMoebiusPartial K| +
          |((Y : ℝ) / 4) * oddMoebiusPartial K - (2 / Real.pi ^ 2) * (Y : ℝ)| :=
        abs_sub_le _ _ _
    _ ≤ 2 * (K : ℝ) + Real.sqrt (Y : ℝ) := add_le_add herr1 herr2
    _ ≤ 2 * Real.sqrt (Y : ℝ) + Real.sqrt (Y : ℝ) := by linarith
    _ ≤ 3 * Real.sqrt (Y : ℝ) + 1 := by linarith

/-! ### Exact decomposition and asymptotic of `(imagQuadRadicands X).card` -/

private theorem int_squarefree_neg_natCast {n : ℕ} :
    Squarefree (-(n : ℤ)) ↔ Squarefree n := by
  have hneg : Squarefree (-(n : ℤ)) ↔ Squarefree (n : ℤ) := by
    unfold Squarefree
    simp only [dvd_neg]
  exact hneg.trans Int.squarefree_natCast

/-- Exact four-part partition of `(imagQuadRadicands X).card` into odd residue-class squarefree
counts modulo `4`. -/
private theorem card_imagQuadRadicands_eq (X : ℕ) :
    (imagQuadRadicands X).card =
      sqfreeMod4 3 X + sqfreeMod4 1 (X / 4) + sqfreeMod4 1 (X / 8) + sqfreeMod4 3 (X / 8) := by
  -- Biject `d ∈ imagQuadRadicands X` onto `n = (-d).toNat ∈ PosRad X`
  let PosRad : Finset ℕ :=
    (Finset.Icc 1 X).filter fun n =>
      Squarefree n ∧ (if n % 4 = 3 then n ≤ X else 4 * n ≤ X)
  have hcard_pos : (imagQuadRadicands X).card = PosRad.card := by
    refine Finset.card_bij (fun (d : ℤ) _ => d.natAbs)
      (fun d hd => by
        obtain ⟨hd_neg, hsf, hdisc⟩ := (mem_imagQuadRadicands_iff X d).mp hd
        set n := d.natAbs
        have hd_eq : d = -(n : ℤ) := by omega
        have hn1 : 1 ≤ n := by omega
        rw [imagQuadAbsDiscr_eq hd_neg hsf] at hdisc
        have hmod : (d % 4 = 1) ↔ (n % 4 = 3) := by omega
        have hnX : n ≤ X := by
          split_ifs at hdisc <;> omega
        have hsf_n : Squarefree n := by
          rw [hd_eq, int_squarefree_neg_natCast] at hsf
          exact hsf
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnX⟩, hsf_n, ?_⟩
        by_cases h3 : n % 4 = 3
        · have h1 : d % 4 = 1 := hmod.mpr h3
          simp only [h3, h1, ↓reduceIte] at hdisc ⊢
          exact hdisc
        · have h1 : d % 4 ≠ 1 := fun hc => h3 (hmod.mp hc)
          simp only [h3, h1, ↓reduceIte] at hdisc ⊢
          exact hdisc)
      (fun d₁ hd₁ d₂ hd₂ heq => by
        have h1 := ((mem_imagQuadRadicands_iff X d₁).mp hd₁).1
        have h2 := ((mem_imagQuadRadicands_iff X d₂).mp hd₂).1
        omega)
      (fun n hn => by
        obtain ⟨hnI, hsf, hcond⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hnI
        have hsf_neg : Squarefree (-(n : ℤ)) := int_squarefree_neg_natCast.mpr hsf
        refine ⟨-(n : ℤ), (mem_imagQuadRadicands_iff X (-(n : ℤ))).mpr ⟨by omega,
          hsf_neg, ?_⟩, by simp⟩
        rw [imagQuadAbsDiscr_eq (by omega) hsf_neg]
        have hmod : ((-(n : ℤ)) % 4 = 1) ↔ (n % 4 = 3) := by omega
        have hnatAbs : (-(n : ℤ)).natAbs = n := by simp
        rw [hnatAbs]
        by_cases h3 : n % 4 = 3
        · simp only [h3, hmod.mpr h3, ↓reduceIte] at hcond ⊢; exact hcond
        · have h1 : (-(n : ℤ)) % 4 ≠ 1 := fun hc => h3 (hmod.mp hc)
          simp only [h3, h1, ↓reduceIte] at hcond ⊢; exact hcond)
  rw [hcard_pos]
  -- Partition `PosRad` by `n % 4 = 3`, `n % 4 = 1`, and `n % 4 = 2` (note `n % 4 = 0` is impossible!)
  let P3 := PosRad.filter (fun n => n % 4 = 3)
  let P1 := PosRad.filter (fun n => n % 4 = 1)
  let P2 := PosRad.filter (fun n => n % 4 = 2)
  have hunion : PosRad = P3 ∪ (P1 ∪ P2) := by
    ext n
    simp only [P3, P1, P2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn
      have hsf : Squarefree n := (Finset.mem_filter.mp hn).2.1
      have hnot0 : n % 4 ≠ 0 := by
        intro h0
        have h4 : 2 * 2 ∣ n := by omega
        exact Nat.prime_two.not_isUnit (hsf 2 h4)
      have : n % 4 = 3 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr (Or.inl ⟨hn, h⟩)
      · exact Or.inr (Or.inr ⟨hn, h⟩)
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hd312 : Disjoint P3 (P1 ∪ P2) := by
    rw [Finset.disjoint_left]
    intro n hn3 hn12
    simp only [P3, P1, P2, Finset.mem_union, Finset.mem_filter] at hn3 hn12
    rcases hn12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [P1, P2, Finset.mem_filter] at hn1 hn2
    omega
  rw [hunion, Finset.card_union_of_disjoint hd312, Finset.card_union_of_disjoint hd12]
  have hP3 : P3.card = sqfreeMod4 3 X := by
    unfold sqfreeMod4
    congr 1
    ext n
    simp only [P3, PosRad, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hn1, hnX⟩, hsf, _⟩, h3⟩
      exact ⟨⟨hn1, hnX⟩, hsf, h3⟩
    · rintro ⟨⟨hn1, hnX⟩, hsf, h3⟩
      exact ⟨⟨⟨hn1, hnX⟩, hsf, by simp [h3, hnX]⟩, h3⟩
  have hP1 : P1.card = sqfreeMod4 1 (X / 4) := by
    unfold sqfreeMod4
    congr 1
    ext n
    simp only [P1, PosRad, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hn1, _⟩, hsf, hcond⟩, h1⟩
      have h4n : 4 * n ≤ X := by simp [h1] at hcond; exact hcond
      exact ⟨⟨hn1, by omega⟩, hsf, h1⟩
    · rintro ⟨⟨hn1, hnX4⟩, hsf, h1⟩
      exact ⟨⟨⟨hn1, by omega⟩, hsf, by simp [h1]; omega⟩, h1⟩
  have hP2 : P2.card = sqfreeMod4 1 (X / 8) + sqfreeMod4 3 (X / 8) := by
    -- Biject `n ∈ P2` via `n ↦ n / 2` onto odd squarefree `m ≤ X / 8`
    let OddSq8 := (Finset.Icc 1 (X / 8)).filter (fun m => Squarefree m ∧ m % 2 = 1)
    have hbij : P2.card = OddSq8.card := by
      refine Finset.card_bij (fun n _ => n / 2)
        (fun n hn => by
          have hn1 := Finset.mem_filter.mp hn
          have h2 : n % 4 = 2 := hn1.2
          have hn2 := Finset.mem_filter.mp hn1.1
          have hsf : Squarefree n := hn2.2.1
          have hcond := hn2.2.2
          have h4n : 4 * n ≤ X := by simp only [h2, Nat.reduceEqDiff, ↓reduceIte] at hcond; exact hcond
          set m := n / 2
          have hn_eq : n = 2 * m := by omega
          rw [hn_eq, Nat.squarefree_mul_iff] at hsf
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsf.2.2, by omega⟩)
        (fun n₁ hn₁ n₂ hn₂ heq => by
          have h1 := (Finset.mem_filter.mp hn₁).2
          have h2 := (Finset.mem_filter.mp hn₂).2
          omega)
        (fun m hm => by
          obtain ⟨hmI, hsf, hmo⟩ := Finset.mem_filter.mp hm
          obtain ⟨hm1, hmX8⟩ := Finset.mem_Icc.mp hmI
          have h8m : 8 * m ≤ X := by
            have := Nat.div_mul_le_self X 8
            omega
          have hcop : Nat.Coprime 2 m :=
            Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          have hsf2 : Squarefree (2 * m) :=
            Nat.squarefree_mul_iff.mpr ⟨hcop, Nat.prime_two.squarefree, hsf⟩
          have h2m_mod4 : (2 * m) % 4 = 2 := by omega
          refine ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨by omega, by omega⟩, hsf2, ?_⟩, h2m_mod4⟩, by omega⟩
          simp only [h2m_mod4, Nat.reduceEqDiff, ↓reduceIte]
          omega)
    rw [hbij]
    have hsplit8 : OddSq8 =
        ((Finset.Icc 1 (X / 8)).filter fun m => Squarefree m ∧ m % 4 = 1) ∪
        ((Finset.Icc 1 (X / 8)).filter fun m => Squarefree m ∧ m % 4 = 3) := by
      ext m
      simp only [OddSq8, Finset.mem_union, Finset.mem_filter]
      have hmod : m % 2 = 1 ↔ m % 4 = 1 ∨ m % 4 = 3 := by omega
      tauto
    have hdisj8 : Disjoint
        ((Finset.Icc 1 (X / 8)).filter fun m => Squarefree m ∧ m % 4 = 1)
        ((Finset.Icc 1 (X / 8)).filter fun m => Squarefree m ∧ m % 4 = 3) := by
      rw [Finset.disjoint_left]
      intro m h1 h3
      simp only [Finset.mem_filter] at h1 h3
      omega
    rw [hsplit8, Finset.card_union_of_disjoint hdisj8]
    rfl
  rw [hP3, hP1, hP2]
  ring

/-- Quantitative square-root error bound for the number of imaginary quadratic fields with
`|disc(ℚ(√d))| ≤ X`: `|#(imagQuadRadicands X) - (3 / π^2) * X| ≤ 12 * √X + 8`. -/
theorem abs_card_imagQuadRadicands_sub_le (X : ℕ) :
    |((imagQuadRadicands X).card : ℝ) - (3 / Real.pi ^ 2) * (X : ℝ)| ≤
      12 * Real.sqrt (X : ℝ) + 8 := by
  rw [card_imagQuadRadicands_eq X]
  push_cast
  have h1 := abs_sqfreeMod4_sub_le (r := 3) rfl (by norm_num) X
  have h2 := abs_sqfreeMod4_sub_le (r := 1) rfl (by norm_num) (X / 4)
  have h3 := abs_sqfreeMod4_sub_le (r := 1) rfl (by norm_num) (X / 8)
  have h4 := abs_sqfreeMod4_sub_le (r := 3) rfl (by norm_num) (X / 8)
  have hsqrt4 : Real.sqrt (((X / 4 : ℕ) : ℝ)) ≤ Real.sqrt (X : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self X 4)
  have hsqrt8 : Real.sqrt (((X / 8 : ℕ) : ℝ)) ≤ Real.sqrt (X : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self X 8)
  have hdiv4 : |(2 / Real.pi ^ 2) * (((X / 4 : ℕ) : ℝ)) -
      (2 / Real.pi ^ 2) * ((X : ℝ) / 4)| ≤ 1 := by
    have hpi : (2 / Real.pi ^ 2) ≤ 1 := by
      have : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have h9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      rw [div_le_one (by positivity)]
      linarith
    have hd1 : (((X / 4 : ℕ) : ℝ)) ≤ (X : ℝ) / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      exact_mod_cast Nat.div_mul_le_self X 4
    have hd2 : (X : ℝ) / 4 - 1 ≤ (((X / 4 : ℕ) : ℝ)) := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have hlt : X < (X / 4 + 1) * 4 := by omega
      have hcast : (X : ℝ) ≤ (((X / 4 : ℕ) : ℝ) + 1) * 4 := by exact_mod_cast hlt.le
      linarith
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi ^ 2)]
    have habs : |(((X / 4 : ℕ) : ℝ)) - (X : ℝ) / 4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul hpi habs (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hdiv8 : |(2 / Real.pi ^ 2) * (((X / 8 : ℕ) : ℝ)) -
      (2 / Real.pi ^ 2) * ((X : ℝ) / 8)| ≤ 1 := by
    have hpi : (2 / Real.pi ^ 2) ≤ 1 := by
      have : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have h9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
      rw [div_le_one (by positivity)]
      linarith
    have hd1 : (((X / 8 : ℕ) : ℝ)) ≤ (X : ℝ) / 8 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      exact_mod_cast Nat.div_mul_le_self X 8
    have hd2 : (X : ℝ) / 8 - 1 ≤ (((X / 8 : ℕ) : ℝ)) := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
      have hlt : X < (X / 8 + 1) * 8 := by omega
      have hcast : (X : ℝ) ≤ (((X / 8 : ℕ) : ℝ) + 1) * 8 := by exact_mod_cast hlt.le
      linarith
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi ^ 2)]
    have habs : |(((X / 8 : ℕ) : ℝ)) - (X : ℝ) / 8| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_mul hpi habs (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hident :
      (2 / Real.pi ^ 2) * (X : ℝ) + (2 / Real.pi ^ 2) * ((X : ℝ) / 4) +
        (2 / Real.pi ^ 2) * ((X : ℝ) / 8) + (2 / Real.pi ^ 2) * ((X : ℝ) / 8) =
      (3 / Real.pi ^ 2) * (X : ℝ) := by ring
  rw [← hident]
  rw [abs_le] at h1 h2 h3 h4 hdiv4 hdiv8 ⊢
  exact ⟨by linarith, by linarith⟩

/-- The density of imaginary quadratic fields ordered by absolute discriminant `|disc(ℚ(√d))| ≤ X`
converges to `3 / π ^ 2` as `X → ∞`. -/
theorem tendsto_card_imagQuadRadicands_div :
    Tendsto (fun X : ℕ => ((imagQuadRadicands X).card : ℝ) / (X : ℝ))
      atTop (𝓝 (3 / Real.pi ^ 2)) := by
  have herr_zero :
      Tendsto (fun X : ℕ => (12 * Real.sqrt (X : ℝ) + 8) / (X : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℕ => 12 * ((1 : ℝ) / Real.sqrt (X : ℝ)) + 8 * ((1 : ℝ) / (X : ℝ)))
        atTop (𝓝 (12 * 0 + 8 * 0)) := by
      have hinv : Tendsto (fun X : ℕ => (1 : ℝ) / (X : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hsq : Tendsto (fun X : ℕ => (1 : ℝ) / Real.sqrt (X : ℝ)) atTop (𝓝 0) := by
        have hsqrt_top : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b =>
            ⟨Nat.ceil (max 0 b ^ 2), fun X hX => by
              by_cases hb : b ≤ 0
              · exact hb.trans (Real.sqrt_nonneg _)
              · push Not at hb
                have hmb : max 0 b = b := max_eq_right hb.le
                rw [hmb] at hX
                have hcast : b ^ 2 ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hX)
                exact (Real.le_sqrt hb.le (Nat.cast_nonneg X)).mpr hcast⟩
        exact tendsto_const_nhds.div_atTop hsqrt_top
      exact (hsq.const_mul 12).add (hinv.const_mul 8)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    have hsq_pos : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
    have hsqX : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt hX_pos.le
    rw [add_div]
    congr 1
    · field_simp [hsq_pos.ne', hX_pos.ne']
      linarith
    · ring
  have hsub_zero :
      Tendsto (fun X : ℕ => ((imagQuadRadicands X).card : ℝ) / (X : ℝ) - 3 / Real.pi ^ 2)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_zero
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    rw [Real.norm_eq_abs]
    have hrw : ((imagQuadRadicands X).card : ℝ) / (X : ℝ) - 3 / Real.pi ^ 2 =
        (((imagQuadRadicands X).card : ℝ) - (3 / Real.pi ^ 2) * (X : ℝ)) / (X : ℝ) := by
      field_simp [hX_pos.ne']
    rw [hrw, abs_div, abs_of_pos hX_pos]
    exact div_le_div_of_nonneg_right (abs_card_imagQuadRadicands_sub_le X) hX_pos.le
  have hadd := hsub_zero.add_const (3 / Real.pi ^ 2)
  rw [zero_add] at hadd
  exact hadd.congr fun X => sub_add_cancel _ _

/-- For every finite commutative group `H`, the empirical surjection moment
`imagQuadSurjMoment H X` converges to `1` if and only if the total surjection count across
`d ∈ imagQuadRadicands X` is asymptotic to `(3 / π ^ 2) * X`. -/
theorem tendsto_imagQuadSurjMoment_iff_total_asymptotic (H : Type) [CommGroup H] :
    Tendsto (imagQuadSurjMoment H) atTop (𝓝 (1 : ℝ)) ↔
      Tendsto
        (fun X : ℕ =>
          (∑ d ∈ imagQuadRadicands X, (imagQuadClassSurjCount H d : ℝ)) / (X : ℝ))
        atTop (𝓝 (3 / Real.pi ^ 2)) := by
  constructor
  · intro hmom
    have hmul := hmom.mul tendsto_card_imagQuadRadicands_div
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with X hX
    have hcard_pos : (0 : ℝ) < ((imagQuadRadicands X).card : ℝ) :=
      Nat.cast_pos.mpr (imagQuadRadicands_card_pos hX)
    unfold imagQuadSurjMoment
    rw [div_mul_div_cancel₀ hcard_pos.ne']
  · intro htot
    have hpi_ne : (3 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    have hdiv := htot.div tendsto_card_imagQuadRadicands_div hpi_ne
    rw [div_self hpi_ne] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    change ((∑ d ∈ imagQuadRadicands X, (imagQuadClassSurjCount H d : ℝ)) / (X : ℝ)) /
        (((imagQuadRadicands X).card : ℝ) / (X : ℝ)) =
      imagQuadSurjMoment H X
    unfold imagQuadSurjMoment
    rw [div_div_div_cancel_right₀ hX_pos.ne']

end TruthMines.CohenLenstraImaginaryQuadratic
