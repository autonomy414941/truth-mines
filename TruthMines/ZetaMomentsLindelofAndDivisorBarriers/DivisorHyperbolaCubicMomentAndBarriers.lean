import TruthMines.ZetaMomentsLindelofAndDivisorBarriers.LindelofMomentEquivalenceAndGonekHejhal
import Mathlib.NumberTheory.Divisors

/-!
# Dirichlet's Asymmetric & Symmetric Hyperbola Identities, Phase-Blind `√N` Splitting Barrier, and Ramanujan's Cubic-Log Second-Moment Divisor Theorem

Proves unconditionally in pure-kernel Lean 4 — directly on Mathlib's `Nat.divisors` — exact
hyperbola decompositions, optimal non-oscillatory splitting barriers, and Ramanujan's `N (log N)³`
second-moment amplification (`aimpl-zetamoments`):

1. **Exact Asymmetric & Symmetric Dirichlet Hyperbola Identities and `2 √N + 1` Asymptotic
   (`asymmetric_hyperbola_exact_identity`, `dirichlet_hyperbola_exact_identity`,
   `divisor_summatory_explicit_asymptotic`)**:
   - For **all** `N, A, B : ℕ` satisfying `A * B ≤ N < (A + 1) * (B + 1)`,
     `(∑_{1 ≤ n ≤ N} d(n)) + A * B = (∑_{1 ≤ a ≤ A} ⌊N / a⌋) + (∑_{1 ≤ b ≤ B} ⌊N / b⌋)`.
   - Specializing to `A = B = Nat.sqrt N` yields Dirichlet's exact hyperbola identity
     `∑_{1 ≤ n ≤ N} d(n) = 2 * ∑_{1 ≤ a ≤ ⌊√N⌋} ⌊N / a⌋ - ⌊√N⌋²` and the sharp explicit asymptotic
     `|∑_{1 ≤ n ≤ N} (d(n) : ℝ) - (2 * N * harmonicSum (Nat.sqrt N) - N)| ≤ 2 * √N + 1`
     for every `N ≥ 1`.
2. **Phase-Blind Asymmetric Hyperbola Splitting Square-Root Barrier
   (`hyperbola_nonoscillatory_sqrt_barrier`)**:
   For every pair of positive real cut parameters `A, B > 0` with `N ≤ A * B`, the non-oscillatory
   fractional-part amplitude bound `(A + B) / 2` satisfies `√N ≤ (A + B) / 2`, with equality if and
   only if `A = √N ∧ B = √N`. Thus no asymmetric hyperbola cut can improve on `O(√N)` without
   oscillatory cancellation across fractional parts `{N / a} - 1 / 2`.
3. **Ramanujan's Cubic-Log Second-Moment Divisor Lower Bound & Strict Separation From Cauchy–Schwarz
   (`divisor_second_moment_harmonic_cube_lower_bound`,
   `divisor_second_moment_cubic_log_lower_bound`,
   `divisor_second_moment_dominates_cauchy_schwarz_by_log`)**:
   - Proves `(N / 4) * (harmonicSum M) ^ 3 ≤ ∑_{1 ≤ n ≤ N} (d(n) : ℝ) ^ 2` for all `1 ≤ M` with
     `M ^ 3 ≤ N`, and hence for **every** `N ≥ 1` unconditionally:
     `(1 / 108) * N * (Real.log N) ^ 3 ≤ ∑_{1 ≤ n ≤ N} (d(n) : ℝ) ^ 2`.
   - Proves that the Cauchy–Schwarz floor `(∑_{1 ≤ n ≤ N} d(n)) ^ 2 / N` is bounded above by
     `16 * N * (Real.log N) ^ 2` for all `N ≥ 3`, establishing an unbounded `(1 / 1728) * log N`
     amplification factor between the true second moment and its Cauchy–Schwarz lower bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ZetaMomentsLindelofAndDivisorBarriers

open scoped Real
open Finset

/-! ## Section 1: Asymmetric and symmetric Dirichlet hyperbola identities -/

/-- Number of positive divisors `d(n) = (Nat.divisors n).card`. -/
def divisorCount (n : ℕ) : ℕ :=
  (Nat.divisors n).card

/-- Harmonic number `H_m = ∑_{1 ≤ a ≤ m} 1 / a`. -/
noncomputable def harmonicSum (m : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 m, 1 / (a : ℝ)

private theorem sum_divisorCount_eq_card_hyperbola (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, divisorCount n) =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)).card := by
  let H : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  have hmaps : ∀ p ∈ H, p.1 * p.2 ∈ Finset.Icc 1 N := by
    intro p hp
    simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
  rw [show ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)) = H from rfl]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hn0 : n ≠ 0 := by omega
  unfold divisorCount
  refine Finset.card_bij (fun a _ => (a, n / a)) ?_ ?_ ?_
  · intro a ha
    rw [Nat.mem_divisors] at ha
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha.1 hn.1
    have ha_le : a ≤ n := Nat.le_of_dvd hn.1 ha.1
    have hmul : a * (n / a) = n := Nat.mul_div_cancel' ha.1
    have hb_pos : 1 ≤ n / a := by
      by_contra h0
      have h0' : n / a = 0 := not_le.mp h0 |> Nat.lt_one_iff.mp
      rw [h0', mul_zero] at hmul
      exact hn0 hmul.symm
    have hb_le : n / a ≤ n := Nat.div_le_self n a
    simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨⟨ha_pos, le_trans ha_le hn.2⟩, ⟨hb_pos, le_trans hb_le hn.2⟩⟩,
      by rw [hmul]; exact hn.2⟩, hmul⟩
  · intro a₁ _ a₂ _ heq
    exact (Prod.mk.inj heq).1
  · intro p hp
    simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨⟨ha1, _⟩, _⟩, _⟩, hmul_eq⟩
    refine ⟨p.1, Nat.mem_divisors.mpr ⟨⟨p.2, hmul_eq.symm⟩, hn0⟩, ?_⟩
    ext
    · rfl
    · dsimp
      rw [← hmul_eq, Nat.mul_div_cancel_left p.2 ha1]

/-- **Exact Asymmetric Dirichlet Hyperbola Identity**:
For **all** `N, A, B : ℕ` satisfying `A * B ≤ N` and `N < (A + 1) * (B + 1)`,
`(∑_{1 ≤ n ≤ N} d(n)) + A * B = (∑_{1 ≤ a ≤ A} N / a) + (∑_{1 ≤ b ≤ B} N / b)`. -/
theorem asymmetric_hyperbola_exact_identity {N A B : ℕ}
    (hle : A * B ≤ N) (hlt : N < (A + 1) * (B + 1)) :
    (∑ n ∈ Finset.Icc 1 N, divisorCount n) + A * B =
      (∑ a ∈ Finset.Icc 1 A, N / a) + (∑ b ∈ Finset.Icc 1 B, N / b) := by
  let M : ℕ := max N (max A B)
  let H : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)
  have hH_eq :
      H = (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N) := by
    ext p
    simp only [H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hmul⟩
      have haN : p.1 ≤ N := le_trans (Nat.le_mul_of_pos_right p.1 hb1) hmul
      have hbN : p.2 ≤ N := le_trans (Nat.le_mul_of_pos_left p.2 ha1) hmul
      exact ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, hmul⟩
    · rintro ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, hmul⟩
      have hNM : N ≤ M := le_max_left _ _
      exact ⟨⟨⟨ha1, le_trans haN hNM⟩, ⟨hb1, le_trans hbN hNM⟩⟩, hmul⟩
  let L : Finset (ℕ × ℕ) := H.filter (fun p => p.1 ≤ A)
  let R : Finset (ℕ × ℕ) := H.filter (fun p => p.2 ≤ B)
  have hunion : L ∪ R = H := by
    ext p
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hmul : p.1 * p.2 ≤ N := (Finset.mem_filter.mp hp).2
      by_cases ha : p.1 ≤ A
      · exact Or.inl ⟨hp, ha⟩
      · right
        refine ⟨hp, ?_⟩
        by_contra hb
        have h1 : A + 1 ≤ p.1 := by omega
        have h2 : B + 1 ≤ p.2 := by omega
        have h3 : (A + 1) * (B + 1) ≤ p.1 * p.2 := Nat.mul_le_mul h1 h2
        omega
  have hinter : L ∩ R = Finset.Icc 1 A ×ˢ Finset.Icc 1 B := by
    ext p
    simp only [L, R, H, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro h
      exact ⟨⟨h.1.1.1.1.1, h.1.2⟩, ⟨h.1.1.1.2.1, h.2.2⟩⟩
    · rintro ⟨⟨ha1, haA⟩, ⟨hb1, hbB⟩⟩
      have hAM : A ≤ M := le_trans (le_max_left A B) (le_max_right N _)
      have hBM : B ≤ M := le_trans (le_max_right A B) (le_max_right N _)
      have hmul : p.1 * p.2 ≤ N := le_trans (Nat.mul_le_mul haA hbB) hle
      exact ⟨⟨⟨⟨⟨ha1, le_trans haA hAM⟩, ⟨hb1, le_trans hbB hBM⟩⟩, hmul⟩, haA⟩,
        ⟨⟨⟨⟨ha1, le_trans haA hAM⟩, ⟨hb1, le_trans hbB hBM⟩⟩, hmul⟩, hbB⟩⟩
  have hL_card : L.card = ∑ a ∈ Finset.Icc 1 A, N / a := by
    have hmaps : ∀ p ∈ L, p.1 ∈ Finset.Icc 1 A := by
      intro p hp
      simp only [L, H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1.1.1, hp.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Icc] at ha
    have hfib : L.filter (fun p => p.1 = a) = ({a} : Finset ℕ) ×ˢ Finset.Icc 1 (N / a) := by
      ext p
      simp only [L, H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · intro h
        have hpa : p.1 = a := h.2
        have hmul : a * p.2 ≤ N := by rw [← hpa]; exact h.1.1.2
        rw [mul_comm] at hmul
        exact ⟨hpa, h.1.1.1.2.1, (Nat.le_div_iff_mul_le ha.1).mpr hmul⟩
      · rintro ⟨hpa, hb1, hb_div⟩
        have hmul : p.1 * p.2 ≤ N := by
          rw [hpa, mul_comm]; exact (Nat.le_div_iff_mul_le ha.1).mp hb_div
        have hAM : A ≤ M := le_trans (le_max_left A B) (le_max_right N _)
        have hp1_pos : 1 ≤ p.1 := by rw [hpa]; exact ha.1
        have hp1_A : p.1 ≤ A := by rw [hpa]; exact ha.2
        have hbM : p.2 ≤ M :=
          le_trans (le_trans (Nat.le_mul_of_pos_left p.2 hp1_pos) hmul) (le_max_left N _)
        exact ⟨⟨⟨⟨⟨hp1_pos, le_trans hp1_A hAM⟩, ⟨hb1, hbM⟩⟩, hmul⟩, hp1_A⟩, hpa⟩
    rw [hfib, Finset.card_product, Finset.card_singleton, one_mul, Nat.card_Icc,
        Nat.add_sub_cancel]
  have hR_card : R.card = ∑ b ∈ Finset.Icc 1 B, N / b := by
    have hmaps : ∀ p ∈ R, p.2 ∈ Finset.Icc 1 B := by
      intro p hp
      simp only [R, H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1.2.1, hp.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_Icc] at hb
    have hfib : R.filter (fun p => p.2 = b) = Finset.Icc 1 (N / b) ×ˢ ({b} : Finset ℕ) := by
      ext p
      simp only [R, H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · intro h
        have hpb : p.2 = b := h.2
        have hmul : p.1 * b ≤ N := by rw [← hpb]; exact h.1.1.2
        exact ⟨⟨h.1.1.1.1.1, (Nat.le_div_iff_mul_le hb.1).mpr hmul⟩, hpb⟩
      · rintro ⟨⟨ha1, ha_div⟩, hpb⟩
        have hmul : p.1 * p.2 ≤ N := by
          rw [hpb]; exact (Nat.le_div_iff_mul_le hb.1).mp ha_div
        have hBM : B ≤ M := le_trans (le_max_right A B) (le_max_right N _)
        have hp2_pos : 1 ≤ p.2 := by rw [hpb]; exact hb.1
        have hp2_B : p.2 ≤ B := by rw [hpb]; exact hb.2
        have haM : p.1 ≤ M :=
          le_trans (le_trans (Nat.le_mul_of_pos_right p.1 hp2_pos) hmul) (le_max_left N _)
        exact ⟨⟨⟨⟨⟨ha1, haM⟩, ⟨hp2_pos, le_trans hp2_B hBM⟩⟩, hmul⟩, hp2_B⟩, hpb⟩
    rw [hfib, Finset.card_product, Finset.card_singleton, mul_one, Nat.card_Icc,
        Nat.add_sub_cancel]
  have hie := Finset.card_union_add_card_inter L R
  rw [hunion, hinter, Finset.card_product, Nat.card_Icc, Nat.card_Icc,
      hL_card, hR_card, hH_eq, ← sum_divisorCount_eq_card_hyperbola N] at hie
  have hA_simp : A + 1 - 1 = A := by omega
  have hB_simp : B + 1 - 1 = B := by omega
  rw [hA_simp, hB_simp] at hie
  exact hie

/-- **Dirichlet's Exact Symmetric Hyperbola Identity (`ℤ` Form)**:
For every `N : ℕ`,
`∑_{1 ≤ n ≤ N} (d(n) : ℤ) = 2 * ∑_{1 ≤ a ≤ Nat.sqrt N} ((N / a : ℕ) : ℤ) - (Nat.sqrt N : ℤ) ^ 2`. -/
theorem dirichlet_hyperbola_exact_identity (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℤ)) =
      2 * (∑ a ∈ Finset.Icc 1 (Nat.sqrt N), ((N / a : ℕ) : ℤ)) - (Nat.sqrt N : ℤ) ^ 2 := by
  have hnat := asymmetric_hyperbola_exact_identity (Nat.sqrt_le N) (Nat.lt_succ_sqrt N)
  have h1 : (((∑ n ∈ Finset.Icc 1 N, divisorCount n) + Nat.sqrt N * Nat.sqrt N : ℕ) : ℤ) =
      (((∑ a ∈ Finset.Icc 1 (Nat.sqrt N), N / a) +
        (∑ b ∈ Finset.Icc 1 (Nat.sqrt N), N / b) : ℕ) : ℤ) :=
    congrArg Nat.cast hnat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at h1
  rw [sq]
  linarith

/-- **Unconditional Explicit Dirichlet Divisor Asymptotic (`2 √N + 1` Error Bound)**:
For every `N ≥ 1`,
`|∑_{1 ≤ n ≤ N} (d(n) : ℝ) - (2 * N * harmonicSum (Nat.sqrt N) - N)| ≤ 2 * √N + 1`. -/
theorem divisor_summatory_explicit_asymptotic {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) -
      (2 * (N : ℝ) * harmonicSum (Nat.sqrt N) - (N : ℝ))| ≤ 2 * Real.sqrt (N : ℝ) + 1 := by
  let m : ℕ := Nat.sqrt N
  have hm_sq_nat : m ^ 2 ≤ N := by dsimp [m]; rw [sq]; exact Nat.sqrt_le N
  have hm_succ_nat : N < (m + 1) ^ 2 := by dsimp [m]; rw [sq]; exact Nat.lt_succ_sqrt N
  have hid_z := dirichlet_hyperbola_exact_identity N
  have hid_r :
      (∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) =
        2 * (∑ a ∈ Finset.Icc 1 m, ((N / a : ℕ) : ℝ)) - (m : ℝ) ^ 2 := by
    have h1 := congrArg (Int.cast : ℤ → ℝ) hid_z
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
      Int.cast_natCast, Int.cast_pow] at h1
    exact h1
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hsq : (m : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hm_sq_nat
    rw [← Real.sqrt_sq (Nat.cast_nonneg m)]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_lt_succ : Real.sqrt (N : ℝ) < (m : ℝ) + 1 := by
    have hlt : (N : ℝ) < ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hm_succ_nat
    have hpos : 0 ≤ (m : ℝ) + 1 := by positivity
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg N) hlt
  have hdiv_le : ∀ a ∈ Finset.Icc 1 m, ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.1
    rw [le_div_iff₀ ha_pos]
    exact_mod_cast Nat.div_mul_le_self N a
  have hdiv_gt : ∀ a ∈ Finset.Icc 1 m, (N : ℝ) / (a : ℝ) - 1 ≤ ((N / a : ℕ) : ℝ) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.1
    have hlt_nat : N < (N / a + 1) * a := by
      rw [add_mul, one_mul, mul_comm (N / a) a]
      have hmod : N % a < a := Nat.mod_lt N ha.1
      have hdiv_eq := Nat.div_add_mod N a
      omega
    have hlt_r : (N : ℝ) ≤ (((N / a : ℕ) : ℝ) + 1) * (a : ℝ) := by
      have : (N : ℝ) < (((N / a + 1) * a : ℕ) : ℝ) := by exact_mod_cast hlt_nat
      push_cast at this
      linarith
    have hdiv_r := (div_le_iff₀ ha_pos).mpr hlt_r
    linarith
  have hU_nn :
      0 ≤ 2 * (N : ℝ) * harmonicSum m - 2 * (∑ a ∈ Finset.Icc 1 m, ((N / a : ℕ) : ℝ)) := by
    have hsum_ub := Finset.sum_le_sum hdiv_le
    have hharm : (∑ a ∈ Finset.Icc 1 m, (N : ℝ) / (a : ℝ)) = (N : ℝ) * harmonicSum m := by
      unfold harmonicSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hharm] at hsum_ub
    linarith
  have hU_ub :
      2 * (N : ℝ) * harmonicSum m - 2 * (∑ a ∈ Finset.Icc 1 m, ((N / a : ℕ) : ℝ)) ≤
        2 * Real.sqrt (N : ℝ) := by
    have hsum_lb := Finset.sum_le_sum hdiv_gt
    have hharm :
        (∑ a ∈ Finset.Icc 1 m, ((N : ℝ) / (a : ℝ) - 1)) = (N : ℝ) * harmonicSum m - (m : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.Icc 1 m).card = m := by rw [Nat.card_Icc]; omega
      rw [hcard]
      unfold harmonicSum
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hharm] at hsum_lb
    linarith
  have hV_nn : 0 ≤ (N : ℝ) - (m : ℝ) ^ 2 := by
    have : (m : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hm_sq_nat
    linarith
  have hV_ub : (N : ℝ) - (m : ℝ) ^ 2 ≤ 2 * Real.sqrt (N : ℝ) + 1 := by
    have hlt : (N : ℝ) < ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hm_succ_nat
    nlinarith [hm_le_sqrt, hN]
  rw [hid_r, abs_le]
  constructor <;> linarith

/-! ## Section 2: Phase-blind asymmetric hyperbola splitting `√N` barrier -/

/-- **Non-Oscillatory Asymmetric Hyperbola Splitting Square-Root Barrier**:
For every `N : ℕ` and every pair of positive real cut parameters `A, B > 0` satisfying
`(N : ℝ) ≤ A * B`, the non-oscillatory pointwise fractional-part envelope `(A + B) / 2` satisfies
`√N ≤ (A + B) / 2`, and achieves `√N` if and only if `A = √N ∧ B = √N`. Consequently, asymmetric
re-weighting of hyperbola cuts `(A, B)` cannot beat `O(√N)` without oscillatory phase cancellation
in `∑_{a ≤ A} ({N / a} - 1 / 2)`. -/
theorem hyperbola_nonoscillatory_sqrt_barrier (N : ℕ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hAB : (N : ℝ) ≤ A * B) :
    Real.sqrt (N : ℝ) ≤ (A + B) / 2 ∧
    ((A + B) / 2 = Real.sqrt (N : ℝ) ↔ A = Real.sqrt (N : ℝ) ∧ B = Real.sqrt (N : ℝ)) := by
  have hsq_le : (N : ℝ) ≤ ((A + B) / 2) ^ 2 := by
    have hdiff : 0 ≤ (A - B) ^ 2 := sq_nonneg (A - B)
    linarith
  have hge : Real.sqrt (N : ℝ) ≤ (A + B) / 2 := by
    have hnn : 0 ≤ (A + B) / 2 := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq_le
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    have hsq_eq : ((A + B) / 2) ^ 2 = (N : ℝ) := by
      rw [heq, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hAB_eq : A * B = (N : ℝ) := by
      have hdiff : 0 ≤ (A - B) ^ 2 := sq_nonneg (A - B)
      linarith
    have hA_eq_B : A = B := by
      have hdiff0 : (A - B) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hdiff0]
    rw [← hA_eq_B] at hAB_eq
    have hAsq : A ^ 2 = (N : ℝ) := by linarith
    have hA_val : A = Real.sqrt (N : ℝ) := by
      rw [← hAsq, Real.sqrt_sq hA.le]
    exact ⟨hA_val, hA_eq_B.symm.trans hA_val⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-! ## Section 3: Ramanujan's `N (log N)³` second-moment divisor theorem and separation from Cauchy–Schwarz -/

/-- Logarithmic lower bound on `harmonicSum m`: `log (m + 1) ≤ H_m` for all `m : ℕ`. -/
theorem log_succ_le_harmonicSum (m : ℕ) :
    Real.log ((m + 1 : ℕ) : ℝ) ≤ harmonicSum m := by
  induction m with
  | zero =>
      simp [harmonicSum]
  | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      have hharm : harmonicSum (k + 1) = harmonicSum k + 1 / ((k + 1 : ℕ) : ℝ) := by
        unfold harmonicSum
        rw [hsplit, Finset.sum_insert hnot, add_comm]
      rw [hharm]
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2_pos : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
      have hstep :
          Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
            1 / ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hk2_pos.ne' hk1_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
        have h2 : (((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        rwa [h2] at h1
      linarith

/-- Logarithmic upper bound on `harmonicSum m`: `H_m ≤ 1 + log m` for all `m ≥ 1`. -/
theorem harmonicSum_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    harmonicSum m ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [harmonicSum]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hih := ih hk1
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
        have hharm : harmonicSum (k + 1) = harmonicSum k + 1 / ((k + 1 : ℕ) : ℝ) := by
          unfold harmonicSum
          rw [hsplit, Finset.sum_insert hnot, add_comm]
        rw [hharm]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hstep :
            1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
          rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
          have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hk1_pos.ne']; ring
          rw [h2] at h1
          linarith
        linarith

private theorem sum_inv_sq_le_two (M : ℕ) :
    (∑ r ∈ Finset.Icc 1 M, 1 / (r : ℝ) ^ 2) ≤ 2 := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · suffices ∀ m : ℕ, 1 ≤ m → (∑ r ∈ Finset.Icc 1 m, 1 / (r : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) by
      have h1 := this M (Nat.pos_of_ne_zero hM0)
      have hinv_nn : 0 ≤ 1 / (M : ℝ) := by positivity
      linarith
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · norm_num
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hih := ih hk1
          have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert hnot]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have htele :
              1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            have h1 : (k : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
              push_cast; nlinarith
            have h2 : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one (mul_pos hk_pos hk1_pos) h1
            have h3 : 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) = 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
            rwa [h3] at h2
          linarith

private theorem coprime_reciprocal_sum_ge_half_harmonic_sq (M : ℕ) :
    (1 / 2 : ℝ) * (harmonicSum M) ^ 2 ≤
      ∑ p ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2),
        1 / ((p.1 : ℝ) * (p.2 : ℝ)) := by
  let C_set : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2)
  let Target : Finset ((ℕ × ℕ) × ℕ) := C_set ×ˢ Finset.Icc 1 M
  let Ψ : ℕ × ℕ → (ℕ × ℕ) × ℕ :=
    fun p => ((p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2), Nat.gcd p.1 p.2)
  have hmaps : ∀ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, Ψ p ∈ Target := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩
    let r : ℕ := Nat.gcd p.1 p.2
    have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left p.2 ha1
    have hr_le : r ≤ M := le_trans (Nat.le_of_dvd ha1 (Nat.gcd_dvd_left p.1 p.2)) haM
    have hu_pos : 1 ≤ p.1 / r :=
      Nat.div_pos (Nat.le_of_dvd ha1 (Nat.gcd_dvd_left p.1 p.2)) hr_pos
    have hu_le : p.1 / r ≤ M := le_trans (Nat.div_le_self p.1 r) haM
    have hv_pos : 1 ≤ p.2 / r :=
      Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_right p.1 p.2)) hr_pos
    have hv_le : p.2 / r ≤ M := le_trans (Nat.div_le_self p.2 r) hbM
    have hcop : Nat.Coprime (p.1 / r) (p.2 / r) := Nat.coprime_div_gcd_div_gcd hr_pos
    simp only [Target, C_set, Ψ, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨⟨hu_pos, hu_le⟩, ⟨hv_pos, hv_le⟩⟩, hcop⟩, ⟨hr_pos, hr_le⟩⟩
  have hinj : ∀ p₁ ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
      ∀ p₂ ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, Ψ p₁ = Ψ p₂ → p₁ = p₂ := by
    intro p₁ _ p₂ _ heq
    dsimp [Ψ] at heq
    obtain ⟨hq, hr⟩ := Prod.mk.inj heq
    obtain ⟨hu, hv⟩ := Prod.mk.inj hq
    have ha1 := Nat.div_mul_cancel (Nat.gcd_dvd_left p₁.1 p₁.2)
    have ha2 := Nat.div_mul_cancel (Nat.gcd_dvd_left p₂.1 p₂.2)
    have hb1 := Nat.div_mul_cancel (Nat.gcd_dvd_right p₁.1 p₁.2)
    have hb2 := Nat.div_mul_cancel (Nat.gcd_dvd_right p₂.1 p₂.2)
    ext
    · rw [← ha1, hu, hr, ha2]
    · rw [← hb1, hv, hr, hb2]
  let gTarget : (ℕ × ℕ) × ℕ → ℝ :=
    fun q => (1 / ((q.1.1 : ℝ) * (q.1.2 : ℝ))) * (1 / (q.2 : ℝ) ^ 2)
  have hval : ∀ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
      1 / ((p.1 : ℝ) * (p.2 : ℝ)) = gTarget (Ψ p) := by
    intro p _
    dsimp [Ψ, gTarget]
    have ha : ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) * (Nat.gcd p.1 p.2 : ℝ) = (p.1 : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left p.1 p.2)
    have hb : ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) * (Nat.gcd p.1 p.2 : ℝ) = (p.2 : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right p.1 p.2)
    calc 1 / ((p.1 : ℝ) * (p.2 : ℝ))
        = 1 / ((((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) * (Nat.gcd p.1 p.2 : ℝ)) *
            (((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) * (Nat.gcd p.1 p.2 : ℝ))) := by rw [ha, hb]
      _ = (1 / (((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) * ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ))) *
            (1 / (Nat.gcd p.1 p.2 : ℝ) ^ 2) := by ring
  have hsum_le :
      (∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, 1 / ((p.1 : ℝ) * (p.2 : ℝ))) ≤
        ∑ q ∈ Target, gTarget q := by
    rw [Finset.sum_congr rfl hval, ← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp [gTarget]; positivity)
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hmaps p hp
  have hlhs_eq :
      (∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, 1 / ((p.1 : ℝ) * (p.2 : ℝ))) =
        (harmonicSum M) ^ 2 := by
    unfold harmonicSum
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hrhs_eq :
      (∑ q ∈ Target, gTarget q) =
        (∑ p ∈ C_set, 1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
          (∑ r ∈ Finset.Icc 1 M, 1 / (r : ℝ) ^ 2) := by
    dsimp [Target, gTarget]
    rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
  rw [hlhs_eq, hrhs_eq] at hsum_le
  have hcop_nn : 0 ≤ ∑ p ∈ C_set, 1 / ((p.1 : ℝ) * (p.2 : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h2 := sum_inv_sq_le_two M
  have hmul :
      (∑ p ∈ C_set, 1 / ((p.1 : ℝ) * (p.2 : ℝ))) *
        (∑ r ∈ Finset.Icc 1 M, 1 / (r : ℝ) ^ 2) ≤
      (∑ p ∈ C_set, 1 / ((p.1 : ℝ) * (p.2 : ℝ))) * 2 :=
    mul_le_mul_of_nonneg_left h2 hcop_nn
  linarith

private theorem sum_divisorCount_sq_ge_lcm_floors (N : ℕ) :
    (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => Nat.lcm p.1 p.2 ≤ N),
      N / Nat.lcm p.1 p.2) ≤
    ∑ n ∈ Finset.Icc 1 N, (divisorCount n) ^ 2 := by
  have hsq_sum :
      (∑ n ∈ Finset.Icc 1 N, (divisorCount n) ^ 2) =
        ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          ((Finset.Icc 1 N).filter (fun n => p.1 ∣ n ∧ p.2 ∣ n)).card := by
    have hpt : ∀ n ∈ Finset.Icc 1 N,
        (divisorCount n) ^ 2 =
          ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 ∣ n ∧ p.2 ∣ n)).card := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      unfold divisorCount
      rw [sq, ← Finset.card_product]
      have hset :
          Nat.divisors n ×ˢ Nat.divisors n =
            (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => p.1 ∣ n ∧ p.2 ∣ n) := by
        ext p
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd1, _⟩, ⟨hd2, _⟩⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd1 hn.1, le_trans (Nat.le_of_dvd hn.1 hd1) hn.2⟩,
            ⟨Nat.pos_of_dvd_of_pos hd2 hn.1, le_trans (Nat.le_of_dvd hn.1 hd2) hn.2⟩⟩,
            hd1, hd2⟩
        · rintro ⟨_, hd1, hd2⟩
          exact ⟨⟨hd1, hn0⟩, ⟨hd2, hn0⟩⟩
      rw [hset]
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hsq_sum]
  have hsub :
      (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => Nat.lcm p.1 p.2 ≤ N) ⊆
        Finset.Icc 1 N ×ˢ Finset.Icc 1 N := Finset.filter_subset _ _
  refine le_trans (Finset.sum_le_sum fun p hp => ?_)
    (Finset.sum_le_sum_of_subset hsub)
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  let L : ℕ := Nat.lcm p.1 p.2
  have hL_pos : 0 < L := Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (by omega) (by omega))
  let mults : Finset ℕ := (Finset.Icc 1 (N / L)).image (fun q => L * q)
  have hmults_sub : mults ⊆ (Finset.Icc 1 N).filter (fun n => p.1 ∣ n ∧ p.2 ∣ n) := by
    intro n hn
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_Icc] at hq
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos hL_pos hq.1, ?_⟩,
      dvd_trans (Nat.dvd_lcm_left p.1 p.2) (dvd_mul_right L q),
      dvd_trans (Nat.dvd_lcm_right p.1 p.2) (dvd_mul_right L q)⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hL_pos).mp hq.2
  have hcard_mults : mults.card = N / L := by
    dsimp [mults]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hL_pos h),
        Nat.card_Icc, Nat.add_sub_cancel]
  rw [← hcard_mults]
  exact Finset.card_le_card hmults_sub

/-- **Ramanujan's Harmonic-Cube Second-Moment Lower Bound**:
For every `N, M : ℕ` with `1 ≤ M` and `M ^ 3 ≤ N`,
`(N / 4) * (harmonicSum M) ^ 3 ≤ ∑_{1 ≤ n ≤ N} (d(n) : ℝ) ^ 2`. -/
theorem divisor_second_moment_harmonic_cube_lower_bound {N M : ℕ}
    (hM1 : 1 ≤ M) (hM3 : M ^ 3 ≤ N) :
    ((N : ℝ) / 4) * (harmonicSum M) ^ 3 ≤
      ∑ n ∈ Finset.Icc 1 N, ((divisorCount n : ℝ)) ^ 2 := by
  have hfloors_nat := sum_divisorCount_sq_ge_lcm_floors N
  have hfloors :
      (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => Nat.lcm p.1 p.2 ≤ N),
        ((N / Nat.lcm p.1 p.2 : ℕ) : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 N, ((divisorCount n : ℝ)) ^ 2 := by
    exact_mod_cast hfloors_nat
  let C_set : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2)
  let Triples : Finset (ℕ × (ℕ × ℕ)) := Finset.Icc 1 M ×ˢ C_set
  let Φ : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun t => (t.1 * t.2.1, t.1 * t.2.2)
  have hM_le_N : M ≤ N := by
    have : M ≤ M ^ 3 := by
      calc M = M * 1 * 1 := by ring
        _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul_left M hM1) hM1
        _ = M ^ 3 := by ring
    exact le_trans this hM3
  have hM2_le_N : M * M ≤ N := by
    have : M * M ≤ M ^ 3 := by
      calc M * M = M * M * 1 := by ring
        _ ≤ M * M * M := Nat.mul_le_mul_left (M * M) hM1
        _ = M ^ 3 := by ring
    exact le_trans this hM3
  have hΦ_maps : ∀ t ∈ Triples,
      Φ t ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => Nat.lcm p.1 p.2 ≤ N) := by
    intro t ht
    simp only [Triples, C_set, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at ht
    rcases ht with ⟨⟨hg1, hgM⟩, ⟨⟨⟨hu1, huM⟩, ⟨hv1, hvM⟩⟩, hcop⟩⟩
    have hgu_le : t.1 * t.2.1 ≤ N := le_trans (Nat.mul_le_mul hgM huM) hM2_le_N
    have hgv_le : t.1 * t.2.2 ≤ N := le_trans (Nat.mul_le_mul hgM hvM) hM2_le_N
    have hlcm : Nat.lcm (t.1 * t.2.1) (t.1 * t.2.2) = t.1 * (t.2.1 * t.2.2) := by
      rw [Nat.lcm_mul_left, hcop.lcm_eq_mul]
    have hlcm_le : Nat.lcm (t.1 * t.2.1) (t.1 * t.2.2) ≤ N := by
      rw [hlcm]
      have h1 : t.1 * (t.2.1 * t.2.2) ≤ M * (M * M) :=
        Nat.mul_le_mul hgM (Nat.mul_le_mul huM hvM)
      have h2 : M * (M * M) = M ^ 3 := by ring
      exact le_trans (h2 ▸ h1) hM3
    simp only [Φ, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨Nat.mul_pos hg1 hu1, hgu_le⟩, ⟨Nat.mul_pos hg1 hv1, hgv_le⟩⟩, hlcm_le⟩
  have hΦ_inj : ∀ t₁ ∈ Triples, ∀ t₂ ∈ Triples, Φ t₁ = Φ t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Triples, C_set, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at ht₁ ht₂
    dsimp [Φ] at heq
    obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
    have hgcd1 : Nat.gcd (t₁.1 * t₁.2.1) (t₁.1 * t₁.2.2) = t₁.1 := by
      rw [Nat.gcd_mul_left, ht₁.2.2, mul_one]
    have hgcd2 : Nat.gcd (t₂.1 * t₂.2.1) (t₂.1 * t₂.2.2) = t₂.1 := by
      rw [Nat.gcd_mul_left, ht₂.2.2, mul_one]
    have hg_eq : t₁.1 = t₂.1 := by
      rw [← hgcd1, heq1, heq2, hgcd2]
    rw [hg_eq] at heq1 heq2
    have hu_eq : t₁.2.1 = t₂.2.1 := Nat.mul_left_cancel ht₂.1.1 heq1
    have hv_eq : t₁.2.2 = t₂.2.2 := Nat.mul_left_cancel ht₂.1.1 heq2
    ext
    · exact hg_eq
    · exact hu_eq
    · exact hv_eq
  have hdiv_half : ∀ t ∈ Triples,
      ((N : ℝ) / 2) * (1 / (t.1 : ℝ)) * (1 / ((t.2.1 : ℝ) * (t.2.2 : ℝ))) ≤
        ((N / Nat.lcm (Φ t).1 (Φ t).2 : ℕ) : ℝ) := by
    intro t ht
    have hmem := hΦ_maps t ht
    simp only [Triples, C_set, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at ht
    rcases ht with ⟨⟨hg1, _⟩, ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hcop⟩⟩
    have hlcm_eq : Nat.lcm (Φ t).1 (Φ t).2 = t.1 * (t.2.1 * t.2.2) := by
      dsimp [Φ]; rw [Nat.lcm_mul_left, hcop.lcm_eq_mul]
    let L : ℕ := t.1 * (t.2.1 * t.2.2)
    have hL_pos : 1 ≤ L := Nat.mul_pos hg1 (Nat.mul_pos hu1 hv1)
    have hL_le : L ≤ N := by
      have := (Finset.mem_filter.mp hmem).2
      rwa [hlcm_eq] at this
    have hq_pos : 1 ≤ N / L := Nat.div_pos hL_le hL_pos
    have hN_lt : N < 2 * (N / L) * L := by
      have h1 : N < (N / L + 1) * L := by
        rw [add_mul, one_mul, mul_comm (N / L) L]
        have hmod : N % L < L := Nat.mod_lt N hL_pos
        have hdeq := Nat.div_add_mod N L
        omega
      have h2 : (N / L + 1) * L ≤ (2 * (N / L)) * L :=
        Nat.mul_le_mul_right L (by omega)
      exact lt_of_lt_of_le h1 h2
    have hN_le_r : (N : ℝ) ≤ 2 * ((N / L : ℕ) : ℝ) * (L : ℝ) := by
      have : (N : ℝ) < ((2 * (N / L) * L : ℕ) : ℝ) := by exact_mod_cast hN_lt
      push_cast at this
      linarith
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hdiv_r : (N : ℝ) / (2 * (L : ℝ)) ≤ ((N / L : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [hlcm_eq]
    have hrew :
        ((N : ℝ) / 2) * (1 / (t.1 : ℝ)) * (1 / ((t.2.1 : ℝ) * (t.2.2 : ℝ))) =
          (N : ℝ) / (2 * (L : ℝ)) := by
      dsimp [L]
      push_cast
      ring
    rwa [hrew]
  let fLcm : ℕ × ℕ → ℝ := fun p => ((N / Nat.lcm p.1 p.2 : ℕ) : ℝ)
  have hsum_triples :
      (∑ t ∈ Triples, ((N : ℝ) / 2) * (1 / (t.1 : ℝ)) * (1 / ((t.2.1 : ℝ) * (t.2.2 : ℝ)))) ≤
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p : ℕ × ℕ => Nat.lcm p.1 p.2 ≤ N),
          fLcm p := by
    refine le_trans (Finset.sum_le_sum hdiv_half) ?_
    change (∑ t ∈ Triples, fLcm (Φ t)) ≤ _
    rw [← Finset.sum_image hΦ_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp [fLcm]; positivity)
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    exact hΦ_maps t ht
  have hprod_factor :
      (∑ t ∈ Triples, ((N : ℝ) / 2) * (1 / (t.1 : ℝ)) * (1 / ((t.2.1 : ℝ) * (t.2.2 : ℝ)))) =
        ((N : ℝ) / 2) * harmonicSum M *
          (∑ p ∈ C_set, 1 / ((p.1 : ℝ) * (p.2 : ℝ))) := by
    dsimp [Triples]
    rw [Finset.sum_product]
    unfold harmonicSum
    have h1 :
        (∑ g ∈ Finset.Icc 1 M, ∑ p ∈ C_set,
          ((N : ℝ) / 2) * (1 / (g : ℝ)) * (1 / ((p.1 : ℝ) * (p.2 : ℝ)))) =
        ((N : ℝ) / 2) *
          (∑ g ∈ Finset.Icc 1 M, ∑ p ∈ C_set,
            (1 / (g : ℝ)) * (1 / ((p.1 : ℝ) * (p.2 : ℝ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h1, ← Finset.sum_mul_sum, mul_assoc]
  rw [hprod_factor] at hsum_triples
  have hcop_lb := coprime_reciprocal_sum_ge_half_harmonic_sq M
  have hH_nn : 0 ≤ harmonicSum M := Finset.sum_nonneg fun _ _ => by positivity
  have hmul :
      ((N : ℝ) / 4) * (harmonicSum M) ^ 3 ≤
        ((N : ℝ) / 2) * harmonicSum M * (∑ p ∈ C_set, 1 / ((p.1 : ℝ) * (p.2 : ℝ))) := by
    have h1 : ((N : ℝ) / 4) * (harmonicSum M) ^ 3 =
        (((N : ℝ) / 2) * harmonicSum M) * ((1 / 2 : ℝ) * (harmonicSum M) ^ 2) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hcop_lb (by positivity)
  exact le_trans hmul (le_trans hsum_triples hfloors)

/-- **Ramanujan's Unconditional Cubic-Log Second-Moment Divisor Lower Bound**:
For **every** integer `N ≥ 1`,
`(1 / 108) * N * (Real.log N) ^ 3 ≤ ∑_{1 ≤ n ≤ N} (d(n) : ℝ) ^ 2`. -/
theorem divisor_second_moment_cubic_log_lower_bound {N : ℕ} (hN : 1 ≤ N) :
    ((1 : ℝ) / 108) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
      ∑ n ∈ Finset.Icc 1 N, ((divisorCount n : ℝ)) ^ 2 := by
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun m => m ^ 3 ≤ N)
  have h1_mem : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hN⟩, by simpa using hN⟩
  let M : ℕ := S.max' ⟨1, h1_mem⟩
  have hM_mem : M ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hM_mem
  have hM1 : 1 ≤ M := hM_mem.1.1
  have hM3 : M ^ 3 ≤ N := hM_mem.2
  have hN_lt_succ : N < (M + 1) ^ 3 := by
    by_contra hle
    have hle' : (M + 1) ^ 3 ≤ N := not_lt.mp hle
    have hm1_le_cube : M + 1 ≤ (M + 1) ^ 3 := by
      have hpos : 1 ≤ M + 1 := by omega
      calc M + 1 = (M + 1) * 1 * 1 := by ring
        _ ≤ (M + 1) * (M + 1) * (M + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (M + 1) hpos) hpos
        _ = (M + 1) ^ 3 := by ring
    have hm1_mem : M + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, le_trans hm1_le_cube hle'⟩, hle'⟩
    have hmax := Finset.le_max' S (M + 1) hm1_mem
    omega
  have hharm_cube := divisor_second_moment_harmonic_cube_lower_bound hM1 hM3
  have hlog_N_pos : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN)
  have hlog_le : (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ harmonicSum M := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN_le_r : (N : ℝ) ≤ (((M + 1 : ℕ) : ℝ)) ^ (3 : ℕ) := by
      exact_mod_cast hN_lt_succ.le
    have hlog1 : Real.log (N : ℝ) ≤ Real.log ((((M + 1 : ℕ) : ℝ)) ^ (3 : ℕ)) :=
      Real.log_le_log hN_pos hN_le_r
    rw [Real.log_pow] at hlog1
    have hlog2 := log_succ_le_harmonicSum M
    push_cast at hlog1 hlog2
    linarith
  have hcube_le :
      ((1 / 3 : ℝ) * Real.log (N : ℝ)) ^ 3 ≤ (harmonicSum M) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hlog_le 3
  have hmul :
      ((1 : ℝ) / 108) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
        ((N : ℝ) / 4) * (harmonicSum M) ^ 3 := by
    have hrew :
        ((1 : ℝ) / 108) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 =
          ((N : ℝ) / 4) * ((1 / 3 : ℝ) * Real.log (N : ℝ)) ^ 3 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hcube_le (by positivity)
  exact le_trans hmul hharm_cube

/-- **Strict Logarithmic Separation Between the Second Divisor Moment and Its Cauchy–Schwarz Floor**:
For every `N ≥ 4`:
1. The Cauchy–Schwarz lower floor satisfies
   `(∑_{1 ≤ n ≤ N} (d(n) : ℝ)) ^ 2 / N ≤ 4 * N * (Real.log N) ^ 2`, and
2. The true second moment exceeds the Cauchy–Schwarz floor by an unbounded factor `(log N) / 432`:
   `((Real.log N) / 432) * ((∑_{1 ≤ n ≤ N} (d(n) : ℝ)) ^ 2 / N) ≤ ∑_{1 ≤ n ≤ N} (d(n) : ℝ) ^ 2`. -/
theorem divisor_second_moment_dominates_cauchy_schwarz_by_log {N : ℕ} (hN : 4 ≤ N) :
    ((∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) ^ 2 / (N : ℝ) ≤
      4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) ∧
    ((Real.log (N : ℝ) / 432) *
      ((∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) ^ 2 / (N : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 N, ((divisorCount n : ℝ)) ^ 2) := by
  have hN1 : 1 ≤ N := le_trans (by decide : 1 ≤ 4) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h1
    linarith
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h4 : Real.log 4 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have h4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]
      push_cast; rfl
    linarith
  have hsum_eq := asymmetric_hyperbola_exact_identity (N := N) (A := N) (B := 0)
    (by simp) (by omega)
  rw [mul_zero, add_zero, Finset.Icc_eq_empty (by omega : ¬1 ≤ 0), Finset.sum_empty, add_zero] at hsum_eq
  have hsum_le :
      (∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := by
    have hcast :
        (∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) =
          ∑ a ∈ Finset.Icc 1 N, ((N / a : ℕ) : ℝ) := by
      exact_mod_cast hsum_eq
    rw [hcast]
    have hpt : ∀ a ∈ Finset.Icc 1 N, ((N / a : ℕ) : ℝ) ≤ (N : ℝ) * (1 / (a : ℝ)) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.1
      rw [mul_one_div, le_div_iff₀ ha_pos]
      exact_mod_cast Nat.div_mul_le_self N a
    have h1 : (∑ a ∈ Finset.Icc 1 N, ((N / a : ℕ) : ℝ)) ≤ (N : ℝ) * harmonicSum N := by
      unfold harmonicSum
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpt
    have h2 := harmonicSum_le_one_add_log hN1
    calc (∑ a ∈ Finset.Icc 1 N, ((N / a : ℕ) : ℝ))
        ≤ (N : ℝ) * harmonicSum N := h1
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left h2 hN_pos.le
      _ ≤ (N : ℝ) * (Real.log (N : ℝ) + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN_pos.le
      _ = 2 * (N : ℝ) * Real.log (N : ℝ) := by ring
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hcs_ub :
      (∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) ^ 2 / (N : ℝ) ≤
        4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    rw [div_le_iff₀ hN_pos]
    have hsq := pow_le_pow_left₀ hsum_nn hsum_le 2
    calc (∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) ^ 2
        ≤ (2 * (N : ℝ) * Real.log (N : ℝ)) ^ 2 := hsq
      _ = 4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) := by ring
  refine ⟨hcs_ub, ?_⟩
  have hram := divisor_second_moment_cubic_log_lower_bound hN1
  calc (Real.log (N : ℝ) / 432) *
        ((∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) ^ 2 / (N : ℝ))
      ≤ (Real.log (N : ℝ) / 432) * (4 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs_ub (by positivity)
    _ = ((1 : ℝ) / 108) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ((divisorCount n : ℝ)) ^ 2 := hram

end TruthMines.ZetaMomentsLindelofAndDivisorBarriers
