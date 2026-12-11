import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.ContinuousMap.Weierstrass
import TruthMines.FurstenbergTimesTwoTimesThree.FourierSublatticeReduction

/-!
# Spectral and Infinitesimal Barriers for Furstenberg's `×2, ×3` Conjecture

This module establishes three machine-checked obstructions explaining why classical harmonic-analytic
and linearized Wasserstein approaches fail on Furstenberg's `×2, ×3` Conjecture unless full
non-linear Herglotz–Bochner measure positivity is coupled across multiplicatively independent primes:

1. **The `{2, 3}`-Smooth Wiener–Cesàro Spectral Barrier** (`smoothRaySeq_wiener_cesaro_barrier`):
   The `{2, 3}`-smooth indicator Fourier sequence `smoothRaySeq : ℤ → ℂ`
   (`smoothRaySeq k = 1` if `k = 0` or `|k| = 2^a * 3^b`, and `0` otherwise) satisfies
   * normalization `smoothRaySeq 0 = 1`, Hermitian symmetry `smoothRaySeq (-k) = conj (smoothRaySeq k)`,
     and uniform boundedness `‖smoothRaySeq k‖ ≤ 1`,
   * exact `(×2, ×3)` multiplicative invariance `smoothRaySeq (2 * k) = smoothRaySeq k` and
     `smoothRaySeq (3 * k) = smoothRaySeq k` for all `k ∈ ℤ`, and
   * **Wiener's exact atomlessness `L²`-Cesàro limit**
     $$\lim_{N \to \infty} \frac{1}{2N + 1} \sum_{k = -N}^{N} \|\text{smoothRaySeq}(k)\|^2 = 0,$$
   yet `smoothRaySeq 1 = 1 ≠ 0`. Thus no purely `L²`-Wiener / Cesàro density argument without
   Herglotz–Bochner Toeplitz positivity can deduce `c_k = 0` (`k ≠ 0`).

2. **The `7`-Divisible `8^i`-Arrowhead Herglotz–Bochner Collapse**
   (`no_probability_measure_perturbation_along_smoothRay`):
   Using `8 ≡ 1 (mod 7)` (`7 ∣ (8^{i+1} - 8^{j+1})` for all `i ≠ j`) and `L²(μ)` variance over
   `{8^1, ..., 8^R}`, we prove that for *every* nonzero amplitude `ε ∈ ℂ \ {0}`—no matter how
   small—no Borel probability measure `μ` on `AddCircle (1 : ℝ)` can have Fourier coefficients
   supported on `{0} ∪ {± 2^a 3^b}` with value `ε` along `{8^{i+1}}`.

3. **Benoît Kloeckner's (2015) Infinitesimal / Preimage-Sum Obstruction**
   (`kloecknerPrimitive_continuous`, `kloecknerPrimitive_integral_zero`,
   `kloecknerPrimitive_fourier_one`, `kloecknerPrimitive_two_preimage_sum`,
   `kloecknerPrimitive_three_preimage_sum`):
   Formalizes Kloeckner's (*Ergodic Theory Dynam. Systems* 37 (2017), 1910–1923) continuous
   `W₁`-tangent Kubo primitive on `AddCircle (1 : ℝ)`:
   $$U(x) := \sum_{a = 0}^{\infty} 2^{-a} \sum_{b = 0}^{\infty} 3^{-b}\, e^{2\pi i \cdot 2^a 3^b x}.$$
   We prove that `U` is continuous on `AddCircle (1 : ℝ)`, has zero Haar mean (`∫ U dm = 0`), is
   non-trivial (`∫ U(x) e^{-2π i x} dm(x) = 1 ≠ 0`), and is **simultaneously invariant under both
   the `2`-fold and `3`-fold preimage-sum Kubo operators** for every `t ∈ ℝ`:
   $$U\big(\widetilde{t / 2}\big) + U\big(\widetilde{(t + 1) / 2}\big) = U(\widetilde{t}), \qquad
     U\big(\widetilde{t / 3}\big) + U\big(\widetilde{(t + 1) / 3}\big) + U\big(\widetilde{(t + 2) / 3}\big) = U(\widetilde{t}).$$
   This rules out any proof of Furstenberg's `×2, ×3` Conjecture by first-order linearization around
   Haar measure in Kantorovich–Rubinstein / `W₁` tangent space.
-/

set_option autoImplicit false

namespace TruthMines.FurstenbergTimesTwoTimesThree

open MeasureTheory MeasureTheory.Measure Filter Set Complex

/-! ### 1. The `{2, 3}`-Smooth Wiener–Cesàro Spectral Barrier -/

/-- A natural number `n` is `{2, 3}`-smooth if `n = 2^a * 3^b` for some `a, b ∈ ℕ` (in particular
`n ≥ 1`). -/
def IsTwoThreeSmooth (n : ℕ) : Prop :=
  ∃ a b : ℕ, n = 2 ^ a * 3 ^ b

theorem isTwoThreeSmooth_one : IsTwoThreeSmooth 1 :=
  ⟨0, 0, by norm_num⟩

theorem not_isTwoThreeSmooth_zero : ¬ IsTwoThreeSmooth 0 := by
  rintro ⟨a, b, h⟩
  have : 0 < 2 ^ a * 3 ^ b := by positivity
  omega

private theorem three_pow_mod_two : ∀ b : ℕ, (3 ^ b) % 2 = 1
  | 0 => rfl
  | b + 1 => by
      rw [pow_succ, Nat.mul_mod, three_pow_mod_two b]

private theorem two_pow_mod_three_ne_zero : ∀ a : ℕ, (2 ^ a) % 3 ≠ 0
  | 0 => by decide
  | a + 1 => by
      have ih := two_pow_mod_three_ne_zero a
      rw [pow_succ, Nat.mul_mod]
      omega

theorem isTwoThreeSmooth_two_mul_iff (n : ℕ) :
    IsTwoThreeSmooth (2 * n) ↔ IsTwoThreeSmooth n := by
  constructor
  · rintro ⟨a, b, h⟩
    rcases a with _ | a'
    · have hmod := congrArg (· % 2) h
      simp [three_pow_mod_two b] at hmod
    · refine ⟨a', b, ?_⟩
      rw [pow_succ', mul_assoc] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  · rintro ⟨a, b, rfl⟩
    exact ⟨a + 1, b, by rw [pow_succ']; ring⟩

theorem isTwoThreeSmooth_three_mul_iff (n : ℕ) :
    IsTwoThreeSmooth (3 * n) ↔ IsTwoThreeSmooth n := by
  constructor
  · rintro ⟨a, b, h⟩
    rcases b with _ | b'
    · have hmod := congrArg (· % 3) h
      simp only [pow_zero, mul_one, Nat.mul_mod_right] at hmod
      exact absurd hmod.symm (two_pow_mod_three_ne_zero a)
    · refine ⟨a, b', ?_⟩
      have h' : 3 * n = 3 * (2 ^ a * 3 ^ b') := by rw [h, pow_succ']; ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h'
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b + 1, by rw [pow_succ']; ring⟩

/-- The `{2, 3}`-smooth indicator sequence on `ℤ`: `1` on `{0} ∪ {± 2^a 3^b}` and `0` elsewhere. -/
noncomputable def smoothRaySeq (k : ℤ) : ℂ :=
  open Classical in
  if k = 0 ∨ IsTwoThreeSmooth k.natAbs then 1 else 0

theorem smoothRaySeq_zero : smoothRaySeq 0 = 1 := by
  simp [smoothRaySeq]

theorem smoothRaySeq_one : smoothRaySeq 1 = 1 := by
  classical
  simp [smoothRaySeq, isTwoThreeSmooth_one]

theorem smoothRaySeq_neg (k : ℤ) :
    smoothRaySeq (-k) = starRingEnd ℂ (smoothRaySeq k) := by
  classical
  by_cases hk : k = 0
  · subst hk; simp [smoothRaySeq]
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    unfold smoothRaySeq
    rw [Int.natAbs_neg]
    by_cases hs : IsTwoThreeSmooth k.natAbs <;> simp [hk, hnk, hs]

theorem norm_smoothRaySeq_le_one (k : ℤ) : ‖smoothRaySeq k‖ ≤ 1 := by
  classical
  unfold smoothRaySeq
  split_ifs <;> simp

theorem smoothRaySeq_two_mul (k : ℤ) : smoothRaySeq (2 * k) = smoothRaySeq k := by
  classical
  unfold smoothRaySeq
  by_cases hk : k = 0
  · subst hk; simp
  · have h2k : 2 * k ≠ 0 := mul_ne_zero (by decide) hk
    have hnat : (2 * k).natAbs = 2 * k.natAbs := by
      rw [Int.natAbs_mul]; rfl
    simp [hk, h2k, hnat, isTwoThreeSmooth_two_mul_iff]

theorem smoothRaySeq_three_mul (k : ℤ) : smoothRaySeq (3 * k) = smoothRaySeq k := by
  classical
  unfold smoothRaySeq
  by_cases hk : k = 0
  · subst hk; simp
  · have h3k : 3 * k ≠ 0 := mul_ne_zero (by decide) hk
    have hnat : (3 * k).natAbs = 3 * k.natAbs := by
      rw [Int.natAbs_mul]; rfl
    simp [hk, h3k, hnat, isTwoThreeSmooth_three_mul_iff]

/-- Counting bound: for every `L` and `N < 2^L`, at most `L^2` integers in `{1, ..., N}` are
`{2, 3}`-smooth. -/
theorem card_twoThreeSmooth_le_sq {N L : ℕ} (hNL : N < 2 ^ L) :
    open Classical in
    ((Finset.Icc 1 N).filter IsTwoThreeSmooth).card ≤ L ^ 2 := by
  classical
  let grid : Finset (ℕ × ℕ) := Finset.range L ×ˢ Finset.range L
  have hsub : (Finset.Icc 1 N).filter IsTwoThreeSmooth ⊆
      grid.image (fun ab : ℕ × ℕ => 2 ^ ab.1 * 3 ^ ab.2) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨_, hnN⟩, ⟨a, b, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have ha_lt : a < L := by
      by_contra hge
      replace hge := not_lt.mp hge
      have h1 : 2 ^ L ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hge
      have h2 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
      have h3 : 2 ^ a ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_right _ h2
      omega
    have hb_lt : b < L := by
      by_contra hge
      replace hge := not_lt.mp hge
      have h1 : 2 ^ L ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hge
      have h2 : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by decide) b
      have h3 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      have h4 : 3 ^ b ≤ 2 ^ a * 3 ^ b := Nat.le_mul_of_pos_left _ h3
      omega
    exact ⟨ha_lt, hb_lt⟩
  calc
    ((Finset.Icc 1 N).filter IsTwoThreeSmooth).card
        ≤ (grid.image (fun ab : ℕ × ℕ => 2 ^ ab.1 * 3 ^ ab.2)).card := Finset.card_le_card hsub
    _ ≤ grid.card := Finset.card_image_le
    _ = L ^ 2 := by simp [grid, sq]

private theorem cubic_le_two_pow_aux : ∀ k : ℕ, (k + 9) ^ 2 * (k + 3) ≤ 2 ^ (k + 10)
  | 0 => by decide
  | k + 1 => by
      have ih := cubic_le_two_pow_aux k
      have hstep : (k + 1 + 9) ^ 2 * (k + 1 + 3) ≤ 2 * ((k + 9) ^ 2 * (k + 3)) := by
        have hid : 2 * ((k + 9) ^ 2 * (k + 3)) =
            (k + 1 + 9) ^ 2 * (k + 1 + 3) + (k ^ 3 + 18 * k ^ 2 + 90 * k + 86) := by ring
        omega
      calc
        (k + 1 + 9) ^ 2 * (k + 1 + 3) ≤ 2 * ((k + 9) ^ 2 * (k + 3)) := hstep
        _ ≤ 2 * 2 ^ (k + 10) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1 + 10) := by ring

private theorem cubic_le_two_pow (k : ℕ) : (k + 9) ^ 2 * (k + 1) ≤ 2 ^ (k + 10) :=
  le_trans (Nat.mul_le_mul_left _ (by omega : k + 1 ≤ k + 3)) (cubic_le_two_pow_aux k)

private theorem exists_dyadic_shell {N : ℕ} (hN : 2 ^ 10 ≤ N) :
    ∃ k : ℕ, 2 ^ (k + 10) ≤ N ∧ N < 2 ^ (k + 11) := by
  induction N with
  | zero => omega
  | succ m ih =>
      by_cases hm : 2 ^ 10 ≤ m
      · rcases ih hm with ⟨k, hlo, hhi⟩
        by_cases hlt : m + 1 < 2 ^ (k + 11)
        · exact ⟨k, by omega, hlt⟩
        · have heq : m + 1 = 2 ^ (k + 11) := by omega
          have heq1 : k + 1 + 10 = k + 11 := by omega
          have heq2 : k + 1 + 11 = (k + 11) + 1 := by omega
          refine ⟨k + 1, ?_, ?_⟩
          · rw [heq1, heq]
          · rw [heq2, pow_succ', heq]
            have hpos : 0 < 2 ^ (k + 11) := by positivity
            omega
      · refine ⟨0, by omega, ?_⟩
        omega

/-- **The `{2, 3}`-Smooth Wiener–Cesàro Spectral Barrier**:
`smoothRaySeq` satisfies normalization (`c_0 = 1`), Hermitian symmetry, `‖c_k‖ ≤ 1`, exact `(×2, ×3)`
invariance, and Wiener's exact atomlessness `L²`-Cesàro limit `0`, yet `c_1 = 1 ≠ 0`. -/
theorem smoothRaySeq_wiener_cesaro_barrier :
    smoothRaySeq 0 = 1 ∧
    (∀ k : ℤ, smoothRaySeq (-k) = starRingEnd ℂ (smoothRaySeq k)) ∧
    (∀ k : ℤ, ‖smoothRaySeq k‖ ≤ 1) ∧
    (∀ k : ℤ, smoothRaySeq (2 * k) = smoothRaySeq k) ∧
    (∀ k : ℤ, smoothRaySeq (3 * k) = smoothRaySeq k) ∧
    Tendsto
      (fun N : ℕ => ((2 * (N : ℝ) + 1)⁻¹) *
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖smoothRaySeq k‖ ^ 2)
      atTop (nhds 0) ∧
    smoothRaySeq 1 ≠ 0 := by
  classical
  refine ⟨smoothRaySeq_zero, smoothRaySeq_neg, norm_smoothRaySeq_le_one,
    smoothRaySeq_two_mul, smoothRaySeq_three_mul, ?_, by simp [smoothRaySeq_one]⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨max (2 ^ 10) (2 ^ (K + 10)), fun N hN => ?_⟩
  have hN10 : 2 ^ 10 ≤ N := le_trans (le_max_left _ _) hN
  have hNK : 2 ^ (K + 10) ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_dyadic_shell hN10
  have hK_le_k : K ≤ k := by
    by_contra hlt
    replace hlt : k < K := not_le.mp hlt
    have : 2 ^ (k + 11) ≤ 2 ^ (K + 10) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Bound the symmetric Cesàro sum `∑_{k = -N}^N ‖smoothRaySeq k‖^2 ≤ 1 + 2 * (k + 11)^2`
  have hsum_le :
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖smoothRaySeq j‖ ^ 2) ≤
      (1 + 2 * ((k + 11) ^ 2) : ℝ) := by
    let Spos : Finset ℕ := (Finset.Icc 1 N).filter IsTwoThreeSmooth
    let Tset : Finset ℤ :=
      insert (0 : ℤ) (Spos.image (fun m : ℕ => (m : ℤ)) ∪ Spos.image (fun m : ℕ => -(m : ℤ)))
    have hterm_zero_outside : ∀ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        j ∉ Tset → ‖smoothRaySeq j‖ ^ 2 = 0 := by
      intro j hj hnot
      rw [Finset.mem_Icc] at hj
      have hj0 : j ≠ 0 := by
        intro rfl; exact hnot (Finset.mem_insert_self 0 _)
      have hns : ¬ IsTwoThreeSmooth j.natAbs := by
        intro hs
        apply hnot
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_union]
        have hmem_Spos : j.natAbs ∈ Spos := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hs⟩
        rcases lt_trichotomy j 0 with hlt | rfl | hgt
        · right
          refine Finset.mem_image.mpr ⟨j.natAbs, hmem_Spos, ?_⟩
          omega
        · exact absurd rfl hj0
        · left
          refine Finset.mem_image.mpr ⟨j.natAbs, hmem_Spos, ?_⟩
          omega
      unfold smoothRaySeq
      simp [hj0, hns]
    have hfilter_eq :
        ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖smoothRaySeq j‖ ^ 2 =
        ∑ j ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ Tset), ‖smoothRaySeq j‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(N : ℤ)) (N : ℤ)) (· ∈ Tset)]
      have hzero : ∑ j ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun x => x ∉ Tset),
          ‖smoothRaySeq j‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_filter] at hj
        exact hterm_zero_outside j hj.1 hj.2
      rw [hzero, add_zero]
    rw [hfilter_eq]
    have hle_card :
        (∑ j ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ Tset), ‖smoothRaySeq j‖ ^ 2) ≤
        (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ Tset)).card : ℝ) := by
      calc
        (∑ j ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ Tset), ‖smoothRaySeq j‖ ^ 2)
            ≤ ∑ _ ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ Tset), (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h1 := norm_smoothRaySeq_le_one j
              have h0 : 0 ≤ ‖smoothRaySeq j‖ := norm_nonneg _
              nlinarith
        _ = (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ Tset)).card : ℝ) := by simp
    have hcard_T : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ Tset)).card ≤ 1 + 2 * (k + 11) ^ 2 := by
      have hsubT : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ Tset) ⊆ Tset :=
        fun _ hx => (Finset.mem_filter.mp hx).2
      have hS_le : Spos.card ≤ (k + 11) ^ 2 := card_twoThreeSmooth_le_sq hk_hi
      calc
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ Tset)).card
            ≤ Tset.card := Finset.card_le_card hsubT
        _ ≤ 1 + (Spos.image (fun m : ℕ => (m : ℤ)) ∪ Spos.image (fun m : ℕ => -(m : ℤ))).card :=
              le_trans (Finset.card_insert_le _ _) (by omega)
        _ ≤ 1 + ((Spos.image (fun m : ℕ => (m : ℤ))).card + (Spos.image (fun m : ℕ => -(m : ℤ))).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) 1
        _ ≤ 1 + (Spos.card + Spos.card) :=
              Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
        _ ≤ 1 + ((k + 11) ^ 2 + (k + 11) ^ 2) := by omega
        _ = 1 + 2 * (k + 11) ^ 2 := by ring
    exact le_trans hle_card (by exact_mod_cast hcard_T)
  -- Bound `(1 + 2*(k + 11)^2) / (2*N + 1) ≤ 2 / (k + 1) < ε`
  have hnonneg : 0 ≤ ((2 * (N : ℝ) + 1)⁻¹) *
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖smoothRaySeq j‖ ^ 2 := by
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hnum_le : 1 + 2 * (k + 11) ^ 2 ≤ 4 * (k + 9) ^ 2 := by nlinarith
  have hcub := cubic_le_two_pow k
  have hden_ge : (k + 9) ^ 2 * (k + 1) ≤ N := le_trans hcub hk_lo
  have h2N1_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc
    ((2 * (N : ℝ) + 1)⁻¹) * ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖smoothRaySeq j‖ ^ 2
        ≤ ((2 * (N : ℝ) + 1)⁻¹) * (1 + 2 * ((k + 11 : ℝ) ^ 2)) := by
          exact mul_le_mul_of_nonneg_left (by simpa using hsum_le) (inv_nonneg.mpr h2N1_pos.le)
    _ ≤ ((2 * (((k + 9) ^ 2 * (k + 1) : ℕ) : ℝ))⁻¹) * (4 * ((k + 9 : ℝ) ^ 2)) := by
          have hN_real : (2 * (((k + 9) ^ 2 * (k + 1) : ℕ) : ℝ)) < 2 * (N : ℝ) + 1 := by
            have : (((k + 9) ^ 2 * (k + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hden_ge
            linarith
          have hd_pos : (0 : ℝ) < 2 * (((k + 9) ^ 2 * (k + 1) : ℕ) : ℝ) := by positivity
          have h1 : (2 * (N : ℝ) + 1)⁻¹ ≤ (2 * (((k + 9) ^ 2 * (k + 1) : ℕ) : ℝ))⁻¹ :=
            inv_anti₀ hd_pos hN_real.le
          have h2 : (1 + 2 * ((k + 11 : ℝ) ^ 2)) ≤ 4 * ((k + 9 : ℝ) ^ 2) := by
            exact_mod_cast hnum_le
          exact mul_le_mul h1 h2 (by positivity) (inv_nonneg.mpr hd_pos.le)
    _ = 2 / ((k : ℝ) + 1) := by
          have hk9_ne : ((k : ℝ) + 9) ^ 2 ≠ 0 := by positivity
          push_cast
          field_simp
          ring
    _ ≤ 2 / ((K : ℝ) + 1) := by
          have hKk : ((K : ℝ) + 1) ≤ (k : ℝ) + 1 := by
            have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK_le_k
            linarith
          by_cases hK0 : K = 0
          · subst hK0
            -- Wait: if `K = 0`, `2 / ε < 0` is impossible since `ε > 0`!
            have : (0 : ℝ) < 2 / ε := div_pos two_pos hε
            simp at hK
            linarith
          · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hKk
    _ < 2 / (2 / ε) := by
          have h2eps_pos : (0 : ℝ) < 2 / ε := div_pos two_pos hε
          have hK_lt : 2 / ε < (K : ℝ) + 1 := by linarith
          exact div_lt_div_of_pos_left two_pos h2eps_pos hK_lt
    _ = ε := by field_simp

/-! ### 2. The `7`-Divisible `8^i`-Arrowhead Herglotz–Bochner Collapse -/

private theorem two_three_smooth_not_dvd_seven {n : ℕ} (hs : IsTwoThreeSmooth n) :
    ¬ (7 ∣ n) := by
  rcases hs with ⟨a, b, rfl⟩
  intro hdvd
  have hp : Nat.Prime 7 := by decide
  rcases hp.dvd_mul.mp hdvd with h2 | h3
  · have : 7 ∣ 2 := hp.dvd_of_dvd_pow h2
    omega
  · have : 7 ∣ 3 := hp.dvd_of_dvd_pow h3
    omega

private theorem seven_dvd_eight_pow_diff (i j : ℕ) :
    (7 : ℤ) ∣ ((8 : ℤ) ^ (i + 1) - (8 : ℤ) ^ (j + 1)) := by
  have hsub : ∀ k : ℕ, (7 : ℤ) ∣ ((8 : ℤ) ^ k - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have : (8 : ℤ) ^ (k + 1) - 1 = 8 * ((8 : ℤ) ^ k - 1) + 7 := by ring
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right ih 8) (dvd_refl 7)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hfac : (8 : ℤ) ^ (i + 1) - (8 : ℤ) ^ (j + 1) =
        -((8 : ℤ) ^ (i + 1) * ((8 : ℤ) ^ (j - i) - 1)) := by
      have hj : j + 1 = (i + 1) + (j - i) := by omega
      rw [hj, pow_add]; ring
    rw [hfac]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (hsub (j - i)) _)
  · simp
  · have hfac : (8 : ℤ) ^ (i + 1) - (8 : ℤ) ^ (j + 1) =
        (8 : ℤ) ^ (j + 1) * ((8 : ℤ) ^ (i - j) - 1) := by
      have hi : i + 1 = (j + 1) + (i - j) := by omega
      rw [hi, pow_add]; ring
    rw [hfac]
    exact dvd_mul_of_dvd_right (hsub (i - j)) _

/-- **The `7`-Divisible `8^i`-Arrowhead Herglotz–Bochner Collapse**:
If a Borel probability measure `μ` on `AddCircle (1 : ℝ)` has constant Fourier value `ε` along
`{8^{i+1} : i ∈ ℕ}` and vanishes on all nonzero multiples of `7`, then `ε = 0`. In particular, for
every `ε ≠ 0`, no Borel probability measure on `AddCircle (1 : ℝ)` can have Fourier coefficients
`k ↦ ε · 1_{IsTwoThreeSmooth |k|}` for `k ≠ 0`. -/
theorem eq_zero_of_eight_pow_const_and_seven_mult_zero
    (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ] (ε : ℂ)
    (h8 : ∀ i : ℕ, measureFourierCoeff μ ((8 : ℤ) ^ (i + 1)) = ε)
    (h7 : ∀ k : ℤ, k ≠ 0 → (7 : ℤ) ∣ k → measureFourierCoeff μ k = 0) :
    ε = 0 := by
  by_contra hne
  have hnorm_pos : 0 < ‖ε‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / (‖ε‖ ^ 2))
  have hmain := norm_integral_fourier_sum_sq_le μ (fun i => (8 : ℤ) ^ (i + 1)) R
  have hlhs : ‖∑ i ∈ Finset.range R, measureFourierCoeff μ ((8 : ℤ) ^ (i + 1))‖ ^ 2 =
      ((R : ℝ) ^ 2) * (‖ε‖ ^ 2) := by
    simp [h8, mul_pow]
  have hrhs : (∑ i ∈ Finset.range R, ∑ j ∈ (Finset.range R).erase i,
      ‖measureFourierCoeff μ ((8 : ℤ) ^ (i + 1) - (8 : ℤ) ^ (j + 1))‖) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    have hne_ji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hdiff_ne : (8 : ℤ) ^ (i + 1) - (8 : ℤ) ^ (j + 1) ≠ 0 := by
      intro hsub
      have heq : 8 ^ (i + 1) = 8 ^ (j + 1) := by
        apply Nat.cast_injective (R := ℤ)
        push_cast
        exact sub_eq_zero.mp hsub
      have := Nat.pow_right_injective (by decide : 1 < 8) heq
      omega
    rw [h7 _ hdiff_ne (seven_dvd_eight_pow_diff i j), norm_zero]
  rw [hlhs, hrhs, add_zero] at hmain
  have hgt1 : (1 : ℝ) < (R : ℝ) * (‖ε‖ ^ 2) := (div_lt_iff₀ hnorm_pos).mp hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_trans (div_pos one_pos hnorm_pos) hR
  nlinarith

/-- No Borel probability measure `μ` on `AddCircle (1 : ℝ)` can perturb Haar measure along the
`{2, 3}`-smooth ray (`\hat{μ}(k) = ε · 1_{IsTwoThreeSmooth |k|}` for `k ≠ 0`) for any `ε ≠ 0`. -/
theorem no_probability_measure_perturbation_along_smoothRay
    {ε : ℂ} (hε : ε ≠ 0) :
    ¬ ∃ (μ : Measure (AddCircle (1 : ℝ))), IsProbabilityMeasure μ ∧
      (∀ k : ℤ, k ≠ 0 →
        measureFourierCoeff μ k = (open Classical in if IsTwoThreeSmooth k.natAbs then ε else 0)) := by
  classical
  rintro ⟨μ, hprob, hcoeff⟩
  have := hprob
  refine hε (eq_zero_of_eight_pow_const_and_seven_mult_zero μ ε ?_ ?_)
  · intro i
    have hne : ((8 : ℤ) ^ (i + 1)) ≠ 0 := by positivity
    rw [hcoeff _ hne]
    have hs : IsTwoThreeSmooth ((8 : ℤ) ^ (i + 1)).natAbs := by
      refine ⟨3 * (i + 1), 0, ?_⟩
      have h1 : ((8 : ℤ) ^ (i + 1)).natAbs = 8 ^ (i + 1) := by
        have : ((8 ^ (i + 1) : ℕ) : ℤ) = (8 : ℤ) ^ (i + 1) := by push_cast; rfl
        rw [← this, Int.natAbs_natCast]
      have h82 : (8 : ℕ) = 2 ^ 3 := by decide
      rw [h1, pow_zero, mul_one, h82, ← pow_mul]
    split_ifs
    rfl
  · intro k hk hdvd7
    rw [hcoeff k hk]
    have hns : ¬ IsTwoThreeSmooth k.natAbs := by
      intro hs
      have hdvd_nat : 7 ∣ k.natAbs := Int.natCast_dvd.mp hdvd7
      exact two_three_smooth_not_dvd_seven hs hdvd_nat
    split_ifs
    rfl

/-! ### 3. Benoît Kloeckner's (2015) Infinitesimal / Preimage-Sum Obstruction -/

/-- Inner ternary geometric Fourier sum `V_a(x) = ∑_{b = 0}^∞ 3^{-b} fourier (2^a * 3^b) x`. -/
noncomputable def kloecknerInnerThree (a : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑' b : ℕ, (((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) x

/-- **Kloeckner's Infinitesimal Kubo Primitive** on `AddCircle (1 : ℝ)`:
`U(x) = ∑_{a = 0}^∞ 2^{-a} ∑_{b = 0}^∞ 3^{-b} fourier (2^a * 3^b) x`. -/
noncomputable def kloecknerPrimitive (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑' a : ℕ, (((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x

private theorem norm_fourier_le_one (n : ℤ) (x : AddCircle (1 : ℝ)) :
    ‖fourier n x‖ ≤ 1 := by
  have h := ContinuousMap.norm_coe_le_norm (fourier (T := (1 : ℝ)) n) x
  rw [fourier_norm] at h
  exact h

private theorem norm_inner_term_le (a b : ℕ) (x : AddCircle (1 : ℝ)) :
    ‖(((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) x‖ ≤ ((3 : ℝ)⁻¹) ^ b := by
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_fourier_le_one _ x)

private theorem summable_third_pow : Summable (fun b : ℕ => ((3 : ℝ)⁻¹) ^ b) :=
  summable_geometric_of_lt_one (by positivity) (by norm_num)

private theorem summable_half_pow : Summable (fun a : ℕ => (3 / 2 : ℝ) * ((2 : ℝ)⁻¹) ^ a) :=
  (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (3 / 2 : ℝ)

private theorem summable_kloecknerInnerThree_term (a : ℕ) (x : AddCircle (1 : ℝ)) :
    Summable (fun b : ℕ => (((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) x) :=
  Summable.of_norm_bounded summable_third_pow (fun b => norm_inner_term_le a b x)

theorem continuous_kloecknerInnerThree (a : ℕ) : Continuous (kloecknerInnerThree a) :=
  continuous_tsum
    (fun b => continuous_const.mul (fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b)).continuous)
    summable_third_pow
    (fun b x => norm_inner_term_le a b x)

private theorem norm_kloecknerInnerThree_le (a : ℕ) (x : AddCircle (1 : ℝ)) :
    ‖kloecknerInnerThree a x‖ ≤ (3 / 2 : ℝ) := by
  unfold kloecknerInnerThree
  calc
    ‖∑' b : ℕ, (((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) x‖
        ≤ ∑' b : ℕ, ‖(((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) x‖ :=
          norm_tsum_le_tsum_norm (summable_kloecknerInnerThree_term a x).norm
    _ ≤ ∑' b : ℕ, ((3 : ℝ)⁻¹) ^ b :=
          Summable.tsum_le_tsum (fun b => norm_inner_term_le a b x)
            (summable_kloecknerInnerThree_term a x).norm summable_third_pow
    _ = 3 / 2 := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
          norm_num

private theorem norm_outer_term_le (a : ℕ) (x : AddCircle (1 : ℝ)) :
    ‖(((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x‖ ≤ (3 / 2 : ℝ) * ((2 : ℝ)⁻¹) ^ a := by
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, inv_pow, mul_comm (3 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_kloecknerInnerThree_le a x) (by positivity)

private theorem summable_kloecknerPrimitive_term (x : AddCircle (1 : ℝ)) :
    Summable (fun a : ℕ => (((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x) :=
  Summable.of_norm_bounded summable_half_pow (fun a => norm_outer_term_le a x)

/-- `kloecknerPrimitive` is continuous on `AddCircle (1 : ℝ)`. -/
theorem kloecknerPrimitive_continuous : Continuous kloecknerPrimitive :=
  continuous_tsum
    (fun a => continuous_const.mul (continuous_kloecknerInnerThree a))
    summable_half_pow
    (fun a x => norm_outer_term_le a x)

private theorem tsum_split_zero {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) :=
  ((hf.comp_injective (add_left_injective 1)).hasSum).zero_add.tsum_eq

private theorem fourier_mul_add (n : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem fourier_odd_half_cancel {n : ℤ} (hodd : ¬ (2 : ℤ) ∣ n) (t : ℝ) :
    fourier n ((t / 2 : ℝ) : AddCircle (1 : ℝ)) +
      fourier n (((t + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  let y : AddCircle (1 : ℝ) := ((t / 2 : ℝ) : AddCircle (1 : ℝ))
  let h : AddCircle (1 : ℝ) := (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
  have hsplit : (((t + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) = y + h := by
    have : (t + 1) / 2 = t / 2 + (1 : ℝ) / 2 := by ring
    rw [this, QuotientAddGroup.mk_add]
  rw [hsplit, fourier_mul_add]
  let ω : ℂ := fourier n h
  have hω_sq : ω ^ 2 = 1 := by
    change fourier n h ^ 2 = 1
    rw [sq, ← fourier_mul_add]
    have h2h : h + h = 0 := by
      dsimp [h]
      rw [← QuotientAddGroup.mk_add]
      have : (1 : ℝ) / 2 + (1 : ℝ) / 2 = (1 : ℝ) := by ring
      rw [this, AddCircle.coe_period]
    rw [h2h, fourier_eval_zero]
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    change fourier n (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = 1 at h1
    rw [fourier_apply, ← Circle.coe_one, ← AddCircle.toCircle_zero (T := (1 : ℝ))] at h1
    have hinj := AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Subtype.ext h1)
    have hcoe : n • (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = (((n : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      congr 1; ring
    rw [hcoe, AddCircle.coe_eq_zero_iff] at hinj
    rcases hinj with ⟨k, hk⟩
    rw [zsmul_eq_mul, mul_one] at hk
    have h2k : (2 : ℝ) * (k : ℝ) = (n : ℝ) := by linarith
    have h2k_int : 2 * k = n := by exact_mod_cast h2k
    exact hodd ⟨k, h2k_int.symm⟩
  have hω_neg1 : ω = -1 := by
    have hfac : (ω - 1) * (ω + 1) = 0 := by linear_combination hω_sq
    rcases mul_eq_zero.mp hfac with h_eq1 | h_neg1
    · exact absurd (sub_eq_zero.mp h_eq1) hω_ne1
    · exact eq_neg_of_add_eq_zero_left h_neg1
  change fourier n y + fourier n y * ω = 0
  rw [hω_neg1]; ring

private theorem fourier_not_dvd_three_cancel {n : ℤ} (hnot3 : ¬ (3 : ℤ) ∣ n) (t : ℝ) :
    fourier n ((t / 3 : ℝ) : AddCircle (1 : ℝ)) +
      fourier n (((t + 1) / 3 : ℝ) : AddCircle (1 : ℝ)) +
      fourier n (((t + 2) / 3 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  let y : AddCircle (1 : ℝ) := ((t / 3 : ℝ) : AddCircle (1 : ℝ))
  let h : AddCircle (1 : ℝ) := (((1 : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ))
  have hs1 : (((t + 1) / 3 : ℝ) : AddCircle (1 : ℝ)) = y + h := by
    have : (t + 1) / 3 = t / 3 + (1 : ℝ) / 3 := by ring
    rw [this, QuotientAddGroup.mk_add]
  have hs2 : (((t + 2) / 3 : ℝ) : AddCircle (1 : ℝ)) = y + (h + h) := by
    have : (t + 2) / 3 = t / 3 + ((1 : ℝ) / 3 + (1 : ℝ) / 3) := by ring
    rw [this, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
  rw [hs1, hs2, fourier_mul_add, fourier_mul_add, fourier_mul_add]
  let ω : ℂ := fourier n h
  have hω_cub : ω ^ 3 = 1 := by
    change fourier n h ^ 3 = 1
    have hpow : fourier n h ^ 3 = fourier n (h + (h + h)) := by
      rw [fourier_mul_add, fourier_mul_add]; ring
    rw [hpow]
    have h3h : h + (h + h) = 0 := by
      dsimp [h]
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
      have : (1 : ℝ) / 3 + ((1 : ℝ) / 3 + (1 : ℝ) / 3) = (1 : ℝ) := by ring
      rw [this, AddCircle.coe_period]
    rw [h3h, fourier_eval_zero]
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    change fourier n (((1 : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) = 1 at h1
    rw [fourier_apply, ← Circle.coe_one, ← AddCircle.toCircle_zero (T := (1 : ℝ))] at h1
    have hinj := AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Subtype.ext h1)
    have hcoe : n • (((1 : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) = (((n : ℝ) / 3 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      congr 1; ring
    rw [hcoe, AddCircle.coe_eq_zero_iff] at hinj
    rcases hinj with ⟨k, hk⟩
    rw [zsmul_eq_mul, mul_one] at hk
    have h3k : (3 : ℝ) * (k : ℝ) = (n : ℝ) := by linarith
    have h3k_int : 3 * k = n := by exact_mod_cast h3k
    exact hnot3 ⟨k, h3k_int.symm⟩
  have hsum_ω : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω_cub
    rcases mul_eq_zero.mp hfac with h_eq1 | h0
    · exact absurd (sub_eq_zero.mp h_eq1) hω_ne1
    · exact h0
  change fourier n y + fourier n y * ω + fourier n y * (ω * ω) = 0
  linear_combination (fourier n y) * hsum_ω

/-- **Exact `2`-Fold Preimage-Sum Invariance of Kloeckner's Primitive**:
For every `t ∈ ℝ`, the sum of `kloecknerPrimitive` over the two `×2`-preimages `t / 2` and
`(t + 1) / 2` on `AddCircle (1 : ℝ)` equals `kloecknerPrimitive t`. -/
theorem kloecknerPrimitive_two_preimage_sum (t : ℝ) :
    kloecknerPrimitive ((t / 2 : ℝ) : AddCircle (1 : ℝ)) +
      kloecknerPrimitive (((t + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) =
      kloecknerPrimitive (t : AddCircle (1 : ℝ)) := by
  let x₀ : AddCircle (1 : ℝ) := ((t / 2 : ℝ) : AddCircle (1 : ℝ))
  let x₁ : AddCircle (1 : ℝ) := (((t + 1) / 2 : ℝ) : AddCircle (1 : ℝ))
  have hx₀_mul : circleMulMap 2 x₀ = (t : AddCircle (1 : ℝ)) := by
    dsimp [circleMulMap, x₀]
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1; ring
  have hx₁_mul : circleMulMap 2 x₁ = (t : AddCircle (1 : ℝ)) := by
    dsimp [circleMulMap, x₁]
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have : ((2 : ℕ) : ℝ) * ((t + 1) / 2) = t + (1 : ℝ) := by push_cast; ring
    rw [this, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  unfold kloecknerPrimitive
  rw [← (summable_kloecknerPrimitive_term x₀).tsum_add (summable_kloecknerPrimitive_term x₁)]
  rw [tsum_split_zero ((summable_kloecknerPrimitive_term x₀).add (summable_kloecknerPrimitive_term x₁))]
  -- The `a = 0` term vanishes because `3^b` is odd for every `b`
  have ha0 : (((2 : ℂ) ^ 0)⁻¹ * kloecknerInnerThree 0 x₀ + ((2 : ℂ) ^ 0)⁻¹ * kloecknerInnerThree 0 x₁) = 0 := by
    simp only [pow_zero, inv_one, one_mul]
    unfold kloecknerInnerThree
    rw [← (summable_kloecknerInnerThree_term 0 x₀).tsum_add (summable_kloecknerInnerThree_term 0 x₁)]
    have hzero_fn :
        (fun b : ℕ => (((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ 0 * (3 : ℤ) ^ b) x₀ +
          (((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ 0 * (3 : ℤ) ^ b) x₁) = fun _ => 0 := by
      ext b
      rw [← mul_add]
      have hodd : ¬ (2 : ℤ) ∣ ((2 : ℤ) ^ 0 * (3 : ℤ) ^ b) := by
        simp only [pow_zero, one_mul]
        intro hdvd
        have hdvd_nat : 2 ∣ 3 ^ b := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
        have := three_pow_mod_two b
        omega
      rw [fourier_odd_half_cancel hodd t, mul_zero]
    rw [hzero_fn, tsum_zero]
  rw [ha0, zero_add]
  -- Each `a + 1` term halves the frequency and doubles via the two preimages
  refine tsum_congr fun a => ?_
  have hinner_eq : ∀ y : AddCircle (1 : ℝ), circleMulMap 2 y = (t : AddCircle (1 : ℝ)) →
      kloecknerInnerThree (a + 1) y = kloecknerInnerThree a (t : AddCircle (1 : ℝ)) := by
    intro y hy
    unfold kloecknerInnerThree
    refine tsum_congr fun b => ?_
    congr 1
    have hfreq : (2 : ℤ) ^ (a + 1) * (3 : ℤ) ^ b = ((2 : ℕ) : ℤ) * ((2 : ℤ) ^ a * (3 : ℤ) ^ b) := by
      push_cast; rw [pow_succ']; ring
    rw [hfreq, ← fourier_comp_circleMulMap 2 _ y, hy]
  rw [hinner_eq x₀ hx₀_mul, hinner_eq x₁ hx₁_mul, pow_succ]
  have h2ne : (2 : ℂ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  field_simp [h2ne]
  ring

/-- **Exact `3`-Fold Preimage-Sum Invariance of Kloeckner's Primitive**:
For every `t ∈ ℝ`, the sum of `kloecknerPrimitive` over the three `×3`-preimages `t / 3`,
`(t + 1) / 3`, and `(t + 2) / 3` on `AddCircle (1 : ℝ)` equals `kloecknerPrimitive t`. -/
theorem kloecknerPrimitive_three_preimage_sum (t : ℝ) :
    kloecknerPrimitive ((t / 3 : ℝ) : AddCircle (1 : ℝ)) +
      kloecknerPrimitive (((t + 1) / 3 : ℝ) : AddCircle (1 : ℝ)) +
      kloecknerPrimitive (((t + 2) / 3 : ℝ) : AddCircle (1 : ℝ)) =
      kloecknerPrimitive (t : AddCircle (1 : ℝ)) := by
  let y₀ : AddCircle (1 : ℝ) := ((t / 3 : ℝ) : AddCircle (1 : ℝ))
  let y₁ : AddCircle (1 : ℝ) := (((t + 1) / 3 : ℝ) : AddCircle (1 : ℝ))
  let y₂ : AddCircle (1 : ℝ) := (((t + 2) / 3 : ℝ) : AddCircle (1 : ℝ))
  have hy₀_mul : circleMulMap 3 y₀ = (t : AddCircle (1 : ℝ)) := by
    dsimp [circleMulMap, y₀]
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]; congr 1; ring
  have hy₁_mul : circleMulMap 3 y₁ = (t : AddCircle (1 : ℝ)) := by
    dsimp [circleMulMap, y₁]
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have : ((3 : ℕ) : ℝ) * ((t + 1) / 3) = t + (1 : ℝ) := by push_cast; ring
    rw [this, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hy₂_mul : circleMulMap 3 y₂ = (t : AddCircle (1 : ℝ)) := by
    dsimp [circleMulMap, y₂]
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have : ((3 : ℕ) : ℝ) * ((t + 2) / 3) = t + (1 : ℝ) + (1 : ℝ) := by push_cast; ring
    rw [this, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero, add_zero]
  unfold kloecknerPrimitive
  rw [← (summable_kloecknerPrimitive_term y₀).tsum_add (summable_kloecknerPrimitive_term y₁)]
  rw [← ((summable_kloecknerPrimitive_term y₀).add (summable_kloecknerPrimitive_term y₁)).tsum_add
    (summable_kloecknerPrimitive_term y₂)]
  refine tsum_congr fun a => ?_
  have hfactor :
      (((2 : ℂ) ^ a)⁻¹ * kloecknerInnerThree a y₀ + ((2 : ℂ) ^ a)⁻¹ * kloecknerInnerThree a y₁) +
        ((2 : ℂ) ^ a)⁻¹ * kloecknerInnerThree a y₂ =
      ((2 : ℂ) ^ a)⁻¹ * (kloecknerInnerThree a y₀ + kloecknerInnerThree a y₁ + kloecknerInnerThree a y₂) := by
    ring
  rw [hfactor]
  congr 1
  unfold kloecknerInnerThree
  have hs0 := summable_kloecknerInnerThree_term a y₀
  have hs1 := summable_kloecknerInnerThree_term a y₁
  have hs2 := summable_kloecknerInnerThree_term a y₂
  rw [← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
  rw [tsum_split_zero ((hs0.add hs1).add hs2)]
  -- `b = 0` term vanishes because `3 ∤ 2^a`
  have hb0 :
      ((((3 : ℂ) ^ 0)⁻¹ * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ 0) y₀ +
        ((3 : ℂ) ^ 0)⁻¹ * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ 0) y₁) +
        ((3 : ℂ) ^ 0)⁻¹ * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ 0) y₂) = 0 := by
    simp only [pow_zero, inv_one, one_mul, mul_one]
    have hnot3 : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ a := by
      intro hdvd
      have hdvd_nat : 3 ∣ 2 ^ a := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      exact two_pow_mod_three_ne_zero a (Nat.mod_eq_zero_of_dvd hdvd_nat)
    exact fourier_not_dvd_three_cancel hnot3 t
  rw [hb0, zero_add]
  refine tsum_congr fun b => ?_
  have hfreq : (2 : ℤ) ^ a * (3 : ℤ) ^ (b + 1) = ((3 : ℕ) : ℤ) * ((2 : ℤ) ^ a * (3 : ℤ) ^ b) := by
    push_cast; rw [pow_succ']; ring
  have ht0 : fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ (b + 1)) y₀ =
      fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) (t : AddCircle (1 : ℝ)) := by
    rw [hfreq, ← fourier_comp_circleMulMap 3 _ y₀, hy₀_mul]
  have ht1 : fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ (b + 1)) y₁ =
      fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) (t : AddCircle (1 : ℝ)) := by
    rw [hfreq, ← fourier_comp_circleMulMap 3 _ y₁, hy₁_mul]
  have ht2 : fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ (b + 1)) y₂ =
      fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) (t : AddCircle (1 : ℝ)) := by
    rw [hfreq, ← fourier_comp_circleMulMap 3 _ y₂, hy₂_mul]
  rw [ht0, ht1, ht2, pow_succ]
  have h3ne : (3 : ℂ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
  field_simp [h3ne]
  ring

/-- `kloecknerPrimitive` has zero mean against `AddCircle.haarAddCircle`. -/
theorem kloecknerPrimitive_integral_zero :
    (∫ x : AddCircle (1 : ℝ), kloecknerPrimitive x ∂AddCircle.haarAddCircle) = 0 := by
  unfold kloecknerPrimitive
  rw [← integral_tsum_of_summable_integral_norm
    (F := fun a x => (((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x)
    (fun a => ((continuous_const.mul (continuous_kloecknerInnerThree a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)))
    (Summable.of_nonneg_of_le
      (fun a => integral_nonneg fun _ => norm_nonneg _)
      (fun a => by
        calc
          (∫ x : AddCircle (1 : ℝ), ‖(((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x‖ ∂AddCircle.haarAddCircle)
              ≤ ∫ _ : AddCircle (1 : ℝ), ((3 / 2 : ℝ) * ((2 : ℝ)⁻¹) ^ a) ∂AddCircle.haarAddCircle :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
                  (ae_of_all _ fun x => norm_outer_term_le a x)
          _ = (3 / 2 : ℝ) * ((2 : ℝ)⁻¹) ^ a := by simp)
      summable_half_pow)]
  suffices hfn0 : (fun a : ℕ => ∫ x : AddCircle (1 : ℝ), (((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x ∂AddCircle.haarAddCircle) = fun _ => 0 by
    rw [hfn0, tsum_zero]
  ext a
  rw [integral_const_mul]
  have hinner0 : (∫ x : AddCircle (1 : ℝ), kloecknerInnerThree a x ∂AddCircle.haarAddCircle) = 0 := by
    unfold kloecknerInnerThree
    rw [← integral_tsum_of_summable_integral_norm
      (F := fun b x => (((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) x)
      (fun b => ((continuous_const.mul (fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)))
      (Summable.of_nonneg_of_le
        (fun b => integral_nonneg fun _ => norm_nonneg _)
        (fun b => by
          calc
            (∫ x : AddCircle (1 : ℝ), ‖(((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) x‖ ∂AddCircle.haarAddCircle)
                ≤ ∫ _ : AddCircle (1 : ℝ), (((3 : ℝ)⁻¹) ^ b) ∂AddCircle.haarAddCircle :=
                  integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
                    (ae_of_all _ fun x => norm_inner_term_le a b x)
            _ = ((3 : ℝ)⁻¹) ^ b := by simp)
        summable_third_pow)]
    suffices hbfn0 : (fun b : ℕ => ∫ x : AddCircle (1 : ℝ), (((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b) x ∂AddCircle.haarAddCircle) = fun _ => 0 by
      rw [hbfn0, tsum_zero]
    ext b
    rw [integral_const_mul]
    have hfreq_ne : (2 : ℤ) ^ a * (3 : ℤ) ^ b ≠ 0 := by positivity
    change (((3 : ℂ) ^ b)⁻¹) * measureFourierCoeff AddCircle.haarAddCircle ((2 : ℤ) ^ a * (3 : ℤ) ^ b) = 0
    rw [measureFourierCoeff_haarAddCircle_of_ne_zero hfreq_ne, mul_zero]
  rw [hinner0, mul_zero]

/-- Non-triviality of `kloecknerPrimitive`: its first Fourier mode `∫ U(x) e^{-2π i x} dm(x)`
equals `1` (hence `kloecknerPrimitive ≠ 0`). -/
theorem kloecknerPrimitive_fourier_one :
    (∫ x : AddCircle (1 : ℝ), kloecknerPrimitive x * fourier (-1) x ∂AddCircle.haarAddCircle) = 1 := by
  have hterm_outer :
      (fun x : AddCircle (1 : ℝ) => kloecknerPrimitive x * fourier (-1) x) =
      fun x => ∑' a : ℕ, ((((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x) * fourier (-1) x := by
    ext x
    unfold kloecknerPrimitive
    exact ((summable_kloecknerPrimitive_term x).tsum_mul_right (fourier (-1) x)).symm
  rw [hterm_outer, ← integral_tsum_of_summable_integral_norm
    (F := fun a x => ((((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x) * fourier (-1) x)
    (fun a => (((continuous_const.mul (continuous_kloecknerInnerThree a)).mul
      (fourier (-1)).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
    (Summable.of_nonneg_of_le
      (fun a => integral_nonneg fun _ => norm_nonneg _)
      (fun a => by
        calc
          (∫ x : AddCircle (1 : ℝ), ‖((((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x) * fourier (-1) x‖ ∂AddCircle.haarAddCircle)
              ≤ ∫ _ : AddCircle (1 : ℝ), ((3 / 2 : ℝ) * ((2 : ℝ)⁻¹) ^ a) ∂AddCircle.haarAddCircle := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
                  (ae_of_all _ fun x => ?_)
                dsimp only
                rw [norm_mul]
                exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (norm_fourier_le_one (-1) x))
                  (norm_outer_term_le a x)
          _ = (3 / 2 : ℝ) * ((2 : ℝ)⁻¹) ^ a := by simp)
      summable_half_pow)]
  have houter_eval : ∀ a : ℕ,
      (∫ x : AddCircle (1 : ℝ), ((((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x) * fourier (-1) x ∂AddCircle.haarAddCircle) =
      if a = 0 then 1 else 0 := by
    intro a
    have hinner_expand :
        (fun x : AddCircle (1 : ℝ) => ((((2 : ℂ) ^ a)⁻¹) * kloecknerInnerThree a x) * fourier (-1) x) =
        fun x => ∑' b : ℕ, (((2 : ℂ) ^ a)⁻¹) * ((((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b - 1) x) := by
      ext x
      rw [mul_assoc]
      unfold kloecknerInnerThree
      rw [← (summable_kloecknerInnerThree_term a x).tsum_mul_right (fourier (-1) x)]
      rw [← ((summable_kloecknerInnerThree_term a x).mul_right (fourier (-1) x)).tsum_mul_left (((2 : ℂ) ^ a)⁻¹)]
      refine tsum_congr fun b => ?_
      rw [mul_assoc, ← fourier_add]
      congr 2
    rw [hinner_expand, ← integral_tsum_of_summable_integral_norm
      (F := fun b x => (((2 : ℂ) ^ a)⁻¹) * ((((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b - 1) x))
      (fun b => ((continuous_const.mul (continuous_const.mul (fourier _).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)))
      (Summable.of_nonneg_of_le
        (fun b => integral_nonneg fun _ => norm_nonneg _)
        (fun b => by
          calc
            (∫ x : AddCircle (1 : ℝ), ‖(((2 : ℂ) ^ a)⁻¹) * ((((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b - 1) x)‖ ∂AddCircle.haarAddCircle)
                ≤ ∫ _ : AddCircle (1 : ℝ), (((3 : ℝ)⁻¹) ^ b) ∂AddCircle.haarAddCircle := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
                    (ae_of_all _ fun x => ?_)
                  dsimp only
                  rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
                    norm_inv, norm_pow, Complex.norm_ofNat, ← inv_pow (3 : ℝ) b]
                  have h2a_le1 : ((2 : ℝ) ^ a)⁻¹ ≤ 1 :=
                    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
                  calc
                    ((2 : ℝ) ^ a)⁻¹ * (((3 : ℝ)⁻¹) ^ b * ‖fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b - 1) x‖)
                        ≤ 1 * (((3 : ℝ)⁻¹) ^ b * 1) :=
                          mul_le_mul h2a_le1
                            (mul_le_mul_of_nonneg_left (norm_fourier_le_one _ x) (by positivity))
                            (by positivity) zero_le_one
                    _ = ((3 : ℝ)⁻¹) ^ b := by ring
            _ = ((3 : ℝ)⁻¹) ^ b := by simp)
        summable_third_pow)]
    by_cases ha : a = 0
    · subst ha
      simp only [ ↓reduceIte, pow_zero, inv_one, one_mul ]
      have hterm_b : ∀ b : ℕ,
          (∫ x : AddCircle (1 : ℝ), (((3 : ℂ) ^ b)⁻¹) * fourier ((3 : ℤ) ^ b - 1) x ∂AddCircle.haarAddCircle) =
          if b = 0 then 1 else 0 := by
        intro b
        by_cases hb : b = 0
        · subst hb; simp
        · simp only [hb, ↓reduceIte]
          rw [integral_const_mul]
          have h3b_gt1 : (1 : ℤ) < (3 : ℤ) ^ b := by
            have : 3 ^ 1 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
            have hcast : (3 : ℤ) ≤ (3 : ℤ) ^ b := by exact_mod_cast this
            omega
          change (((3 : ℂ) ^ b)⁻¹) * measureFourierCoeff AddCircle.haarAddCircle ((3 : ℤ) ^ b - 1) = 0
          rw [measureFourierCoeff_haarAddCircle_of_ne_zero (by omega), mul_zero]
      simp_rw [hterm_b]
      exact tsum_ite_eq 0 1
    · simp only [ha, ↓reduceIte]
      suffices hbfn0 : (fun b : ℕ => ∫ x : AddCircle (1 : ℝ), (((2 : ℂ) ^ a)⁻¹) * ((((3 : ℂ) ^ b)⁻¹) * fourier ((2 : ℤ) ^ a * (3 : ℤ) ^ b - 1) x) ∂AddCircle.haarAddCircle) = fun _ => 0 by
        rw [hbfn0, tsum_zero]
      ext b
      rw [integral_const_mul, integral_const_mul]
      have hgt1 : (1 : ℤ) < (2 : ℤ) ^ a * (3 : ℤ) ^ b := by
        have h2 : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
        have hmul : 2 ≤ 2 ^ a * 3 ^ b := by nlinarith
        have hcast : (2 : ℤ) ≤ (2 : ℤ) ^ a * (3 : ℤ) ^ b := by exact_mod_cast hmul
        omega
      change (((2 : ℂ) ^ a)⁻¹) * ((((3 : ℂ) ^ b)⁻¹) *
        measureFourierCoeff AddCircle.haarAddCircle ((2 : ℤ) ^ a * (3 : ℤ) ^ b - 1)) = 0
      rw [measureFourierCoeff_haarAddCircle_of_ne_zero (by omega), mul_zero, mul_zero]
  simp_rw [houter_eval]
  exact tsum_ite_eq 0 1

theorem kloecknerPrimitive_ne_zero : kloecknerPrimitive ≠ 0 := by
  intro h0
  have h1 := kloecknerPrimitive_fourier_one
  rw [h0] at h1
  simp at h1

end TruthMines.FurstenbergTimesTwoTimesThree
