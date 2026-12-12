import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.GoldbachSpectralReflection.Defs

/-!
# Method Barriers, Shift-Conservation Underdetermination, and Joint-Parity Convolutions

Establishes three structural obstruction and elimination suites for elementary shift-recurrence
and divisor-twisted sieve attacks on the Binary Goldbach Conjecture:

* **Prime-Marginal-Preserving Qazaqzeh–Rawashdeh Shift Obstruction and Singular-Series Jumps**:
  1. In addition to the marginal-free baseline (`zero_goldbach_admits_valid_shift_transition`),
     we formalize Lemma 2.4 equations (2)–(3) and the four shift counts `R_1, R_2, R_3, R_4` of
     Qazaqzeh and Rawashdeh (`arXiv:2611.09007v1`, `qr_lemma_marginal_identities`), and prove
     that along the infinite sequence `n = 105 * m + 3` (`m ≥ 1`), the explicit odd set
     `S = initialOddSubset (oddPrimeMarginal (2 * n))` retains the **exact true odd-prime
     marginals** `oddPrimeMarginal` on all three levels `2n - 2, 2n, 2n + 2`, places `(3, 2x - 3)`
     in the `(Prime, Composite)` class `K_S(2x)`, satisfies all pointwise `τ, ψ` shift transitions
     and `ValidShiftTransitionSystem` with positive `PC` marginals, yet has **zero Goldbach pairs**
     (`G_S(2n - 2) = G_S(2n) = G_S(2n + 2) = 0`) and `(R_1, R_2, R_3, R_4) = (0, 0, 0, 1)`
     (`R_3 ≠ R_4`, `qr_primeMarginal_preserving_shift_obstruction`,
     `primeMarginal_zero_goldbach_valid_shift_transition`);
  2. Along the odd primorial sequence `oddPrimorial cutoff`, the truncated Hardy–Littlewood
     singular series drops to `2` at `oddPrimorial cutoff + 1` while growing unboundedly at
     `oddPrimorial cutoff` (`truncatedSingularSeries_adjacent_jump_unbounded`), refuting any
     uniformly bounded adjacent-even pair-rate assumption.
* **Titchmarsh Hyperbola Rough-Semiprime Elimination and Balanced-Triple Nullspace**:
  For `cutoff * cutoff < n`, `titchmarshHyperbolaDefect cutoff n` equals the count of middle
  divisors `{w ∣ n : cutoff < w ∧ cutoff < n / w}` (`titchmarshHyperbolaDefect_eq_middleDivisors_card`),
  is nonnegative (`titchmarshHyperbolaDefect_nonneg_above_square`), vanishes on every rough prime
  `q > cutoff ≥ 1` (`titchmarshHyperbolaDefect_prime_gt_eq_zero`), is strictly positive (`≥ 1`) on
  every rough semiprime `p * q` with primes `p, q > cutoff`
  (`titchmarshHyperbolaDefect_rough_semiprime_pos`), yet vanishes identically on balanced
  three-prime products `p * q * r > cutoff * cutoff` with `p < q < r ≤ cutoff < p * q`
  (`titchmarshHyperbolaDefect_balanced_triple_eq_zero`).
* **Two-Variable Joint-Parity Liouville Spoof and Exact Square-Convolution Identity**:
  The joint-parity Liouville weight `jointParitySpoofWeight a b = 1 - λ(a) λ(b)` vanishes on
  all prime pairs (`jointParitySpoofWeight_prime_prime_eq_zero`), equals `2` on all Chen `(1, 2)`
  prime-semiprime pairs (`jointParitySpoofWeight_prime_semiprime_eq_two`), is **not**
  Chen-supported (`jointParitySpoofWeight 3 81 = 2` despite `Ω(81) = 4`,
  `jointParitySpoofWeight_three_eightyOne_nonChen_witness`), and satisfies the exact finite
  Dirichlet convolution identity `((λ · τ) * τ)(n) = (1_□ * 1_□)(n)`
  (`twistedDivisor_convolution_eq_square_convolution`), vanishing on every non-square integer
  (`twistedDivisor_convolution_eq_zero_of_not_isSquare`).
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.GoldbachSpectralReflection

/-! ## Elementary Shift-Conservation Underdetermination and Adjacent Singular-Series Jumps -/

/-- Exact conservation, nonnegativity, and capacity constraints for an adjacent even-shift
odd-pair transition `(2 * N) ↦ (2 * N + 2)` partitioning unordered odd pairs into prime-prime
(`ppCount`), prime-nonprime (`pcCount`), and nonprime-nonprime (`ccCount`) classes. -/
structure ValidShiftTransitionSystem (totalOddPairs nextOddPairs : ℕ) where
  ppCount : ℕ
  pcCount : ℕ
  ccCount : ℕ
  ppNext : ℕ
  pcNext : ℕ
  ccNext : ℕ
  transPPtoPC : ℕ
  transPCtoPP : ℕ
  transPCtoCC : ℕ
  transCCtoPC : ℕ
  boundaryPP : ℕ
  boundaryPC : ℕ
  boundaryCC : ℕ
  total_curr : ppCount + pcCount + ccCount = totalOddPairs
  total_next : ppNext + pcNext + ccNext = nextOddPairs
  boundary_sum : totalOddPairs + boundaryPP + boundaryPC + boundaryCC = nextOddPairs
  cap_pp : transPPtoPC ≤ ppCount
  cap_pc : transPCtoPP + transPCtoCC ≤ pcCount
  cap_cc : transCCtoPC ≤ ccCount
  evol_pp : ppNext + transPPtoPC = ppCount + transPCtoPP + boundaryPP
  evol_pc : pcNext + transPCtoPP + transPCtoCC =
    pcCount + transPPtoPC + transCCtoPC + boundaryPC
  evol_cc : ccNext + transCCtoPC = ccCount + transPCtoCC + boundaryCC

/-- Every admissible pair-count growth `totalOddPairs ≤ nextOddPairs` admits a valid nonnegative
shift-transition witness with `ppCount = 0` and `ppNext = 0`: linear shift-conservation identities
alone cannot certify `0 < ppCount` without external prime-distribution input. -/
theorem zero_goldbach_admits_valid_shift_transition {totalOddPairs nextOddPairs : ℕ}
    (hle : totalOddPairs ≤ nextOddPairs) :
    ∃ sys : ValidShiftTransitionSystem totalOddPairs nextOddPairs,
      sys.ppCount = 0 ∧ sys.ppNext = 0 := by
  refine ⟨{
    ppCount := 0
    pcCount := 0
    ccCount := totalOddPairs
    ppNext := 0
    pcNext := 0
    ccNext := nextOddPairs
    transPPtoPC := 0
    transPCtoPP := 0
    transPCtoCC := 0
    transCCtoPC := 0
    boundaryPP := 0
    boundaryPC := 0
    boundaryCC := nextOddPairs - totalOddPairs
    total_curr := by omega
    total_next := by omega
    boundary_sum := by omega
    cap_pp := by omega
    cap_pc := by omega
    cap_cc := by omega
    evol_pp := by omega
    evol_pc := by omega
    evol_cc := by omega
  }, rfl, rfl⟩

/-! ### Prime-Marginal-Preserving Qazaqzeh–Rawashdeh Lemma 2.4 Shift Obstruction -/

/-- Exact parameterization of `oddAntidiagonalFirsts (2 * x)` as `{2 * j + 3 : j < x - 2}` for
every `x ≥ 2`. -/
theorem oddAntidiagonalFirsts_eq_image_range {x : ℕ} (hx : 2 ≤ x) :
    oddAntidiagonalFirsts (2 * x) = (Finset.range (x - 2)).image (fun j => 2 * j + 3) := by
  ext u
  simp only [oddAntidiagonalFirsts, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hu_lo, hu_hi⟩, ⟨k, rfl⟩⟩
    refine ⟨k - 1, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨j + 1, by omega⟩⟩

/-- Exact cardinality `(oddAntidiagonalFirsts (2 * x)).card = x - 2` for every `x ≥ 2`. -/
theorem oddAntidiagonalFirsts_card {x : ℕ} (hx : 2 ≤ x) :
    (oddAntidiagonalFirsts (2 * x)).card = x - 2 := by
  rw [oddAntidiagonalFirsts_eq_image_range hx,
    Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]

/-- Additive reflection `u ↦ 2 * x - u` maps `oddAntidiagonalFirsts (2 * x)` into itself. -/
theorem sub_mem_oddAntidiagonalFirsts {x u : ℕ} (hu : u ∈ oddAntidiagonalFirsts (2 * x)) :
    2 * x - u ∈ oddAntidiagonalFirsts (2 * x) := by
  rcases Finset.mem_filter.mp hu with ⟨huIcc, ⟨k, rfl⟩⟩
  rcases Finset.mem_Icc.mp huIcc with ⟨hu_lo, hu_hi⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨x - k - 1, by omega⟩⟩

/-- Symmetry `H_S(2x) = K_S(2x)` on the ordered odd antidiagonal `I_{2x}`. -/
theorem qrPairCountH_eq_qrPairCountK (x : ℕ) (S : Finset ℕ) :
    qrPairCountH (2 * x) S = qrPairCountK (2 * x) S := by
  unfold qrPairCountH qrPairCountK
  refine Finset.card_bij (fun u _ => 2 * x - u) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huA, hu_not, hmu_in⟩
    have hu_hi : u ≤ 2 * x - 3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp huA).1).2
    have hsub : 2 * x - (2 * x - u) = u := by omega
    exact Finset.mem_filter.mpr
      ⟨sub_mem_oddAntidiagonalFirsts huA, hmu_in, by rwa [hsub]⟩
  · intro a ha b hb hab
    have ha_hi : a ≤ 2 * x - 3 :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hb_hi : b ≤ 2 * x - 3 :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
    omega
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvA, hv_in, hmv_not⟩
    have hv_hi : v ≤ 2 * x - 3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hvA).1).2
    have hsub : 2 * x - (2 * x - v) = v := by omega
    refine ⟨2 * x - v, Finset.mem_filter.mpr
      ⟨sub_mem_oddAntidiagonalFirsts hvA, hmv_not, by rwa [hsub]⟩, hsub⟩

/-- **Qazaqzeh–Rawashdeh Lemma 2.4 Equations (2)–(3)**:
For every `x ≥ 2` and subset `S : Finset ℕ`, the ordered pair counts `(G_S, H_S, K_S, D_S)` on
`I_{2x}` satisfy `G_S + H_S = |I_{2x} ∩ S|` and `D_S + K_S = (x - 2) - |I_{2x} ∩ S|`. -/
theorem qr_lemma_marginal_identities {x : ℕ} (hx : 2 ≤ x) (S : Finset ℕ) :
    qrPairCountG (2 * x) S + qrPairCountH (2 * x) S =
      ((oddAntidiagonalFirsts (2 * x)).filter (· ∈ S)).card ∧
    qrPairCountD (2 * x) S + qrPairCountK (2 * x) S =
      (x - 2) - ((oddAntidiagonalFirsts (2 * x)).filter (· ∈ S)).card := by
  have hGK :
      qrPairCountG (2 * x) S + qrPairCountK (2 * x) S =
        ((oddAntidiagonalFirsts (2 * x)).filter (· ∈ S)).card := by
    unfold qrPairCountG qrPairCountK
    have hdisj : Disjoint
        ((oddAntidiagonalFirsts (2 * x)).filter (fun u => u ∈ S ∧ (2 * x - u) ∈ S))
        ((oddAntidiagonalFirsts (2 * x)).filter (fun u => u ∈ S ∧ (2 * x - u) ∉ S)) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      exact h2.2 h1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hmu : (2 * x - u) ∈ S <;> tauto
  have hDH :
      qrPairCountD (2 * x) S + qrPairCountH (2 * x) S =
        ((oddAntidiagonalFirsts (2 * x)).filter (· ∉ S)).card := by
    unfold qrPairCountD qrPairCountH
    have hdisj : Disjoint
        ((oddAntidiagonalFirsts (2 * x)).filter (fun u => u ∉ S ∧ (2 * x - u) ∉ S))
        ((oddAntidiagonalFirsts (2 * x)).filter (fun u => u ∉ S ∧ (2 * x - u) ∈ S)) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      exact h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hmu : (2 * x - u) ∈ S <;> tauto
  have hpart :
      ((oddAntidiagonalFirsts (2 * x)).filter (· ∈ S)).card +
        ((oddAntidiagonalFirsts (2 * x)).filter (· ∉ S)).card = x - 2 := by
    have hdisj : Disjoint
        ((oddAntidiagonalFirsts (2 * x)).filter (· ∈ S))
        ((oddAntidiagonalFirsts (2 * x)).filter (· ∉ S)) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion :
        (oddAntidiagonalFirsts (2 * x)).filter (· ∈ S) ∪
          (oddAntidiagonalFirsts (2 * x)).filter (· ∉ S) =
          oddAntidiagonalFirsts (2 * x) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hu : u ∈ S <;> tauto
    rw [hunion, oddAntidiagonalFirsts_card hx]
  rw [qrPairCountH_eq_qrPairCountK, hGK]
  rw [qrPairCountH_eq_qrPairCountK] at hDH
  exact ⟨rfl, by omega⟩

/--Along `n = 105 * m + 3` (`m ≥ 1`), both boundary odd numbers `2 * n - 3 = 3 * (70 * m + 1)` and
`2 * n - 1 = 5 * (42 * m + 1)` are composite, so the exact odd-prime marginal is identical across
the consecutive shift triple `(2n - 2, 2n, 2n + 2)`. -/
theorem oddPrimeMarginal_const_along_wheel_triple {m : ℕ} (hm : 1 ≤ m) :
    oddPrimeMarginal (2 * (105 * m + 3 - 1)) = oddPrimeMarginal (2 * (105 * m + 3)) ∧
    oddPrimeMarginal (2 * (105 * m + 3 + 1)) = oddPrimeMarginal (2 * (105 * m + 3)) := by
  set n := 105 * m + 3
  have hn_ge : 108 ≤ n := by omega
  have hcomp_lo : ¬ Nat.Prime (2 * n - 3) := by
    intro hp
    have hdvd : 3 ∣ (2 * n - 3) := ⟨70 * m + 1, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | hself <;> omega
  have hcomp_hi : ¬ Nat.Prime (2 * n - 1) := by
    intro hp
    have hdvd : 5 ∣ (2 * n - 1) := ⟨42 * m + 1, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 5 hdvd with h1 | hself <;> omega
  have hset_lo :
      (oddAntidiagonalFirsts (2 * (n - 1))).filter Nat.Prime =
        (oddAntidiagonalFirsts (2 * n)).filter Nat.Prime := by
    ext u
    simp only [oddAntidiagonalFirsts, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h3, hhi⟩, hodd⟩, hpr⟩
      exact ⟨⟨⟨h3, by omega⟩, hodd⟩, hpr⟩
    · rintro ⟨⟨⟨h3, hhi⟩, hodd⟩, hpr⟩
      have hne1 : u ≠ 2 * n - 3 := fun heq => hcomp_lo (heq ▸ hpr)
      have hne2 : u ≠ 2 * n - 4 := by
        rcases hodd with ⟨k, rfl⟩
        omega
      exact ⟨⟨⟨h3, by omega⟩, hodd⟩, hpr⟩
  have hset_hi :
      (oddAntidiagonalFirsts (2 * (n + 1))).filter Nat.Prime =
        (oddAntidiagonalFirsts (2 * n)).filter Nat.Prime := by
    ext u
    simp only [oddAntidiagonalFirsts, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h3, hhi⟩, hodd⟩, hpr⟩
      have hne1 : u ≠ 2 * n - 1 := fun heq => hcomp_hi (heq ▸ hpr)
      have hne2 : u ≠ 2 * n - 2 := by
        rcases hodd with ⟨k, rfl⟩
        omega
      exact ⟨⟨⟨h3, by omega⟩, hodd⟩, hpr⟩
    · rintro ⟨⟨⟨h3, hhi⟩, hodd⟩, hpr⟩
      exact ⟨⟨⟨h3, by omega⟩, hodd⟩, hpr⟩
  exact ⟨congrArg Finset.card hset_lo, congrArg Finset.card hset_hi⟩

/-- Positivity `1 ≤ oddPrimeMarginal (2 * x)` for every `x ≥ 3` (witnessed by `3`). -/
theorem oddPrimeMarginal_pos {x : ℕ} (hx : 3 ≤ x) :
    1 ≤ oddPrimeMarginal (2 * x) := by
  have hmem : 3 ∈ (oddAntidiagonalFirsts (2 * x)).filter Nat.Prime := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ⟨1, rfl⟩⟩, by decide⟩
  exact Finset.card_pos.mpr ⟨3, hmem⟩

/-- Modulo-`105` surviving index residues `{r < 105 : r % 3 ≠ 0 ∧ r % 5 ≠ 1 ∧ r % 7 ≠ 2}` for
`2 * j + 3` coprime to `105`. -/
def wheelBlockSurvivingResidues : Finset ℕ :=
  (Finset.range 105).filter (fun r => r % 3 ≠ 0 ∧ r % 5 ≠ 1 ∧ r % 7 ≠ 2)

/-- Exact surviving wheel residue count `φ(105) = 48`. -/
theorem wheelBlockSurvivingResidues_card :
    wheelBlockSurvivingResidues.card = 48 := by decide

/-- Modulo-`105` wheel upper bound: for every `m ≥ 1` (`n = 105 * m + 3`),
`2 * oddPrimeMarginal (2 * n) ≤ n - 3`. -/
theorem two_mul_oddPrimeMarginal_le_wheel {m : ℕ} (hm : 1 ≤ m) :
    2 * oddPrimeMarginal (2 * (105 * m + 3)) ≤ (105 * m + 3) - 3 := by
  set n := 105 * m + 3
  have hcard_eq :
      oddPrimeMarginal (2 * n) =
        ((Finset.range (105 * m + 1)).filter (fun j => Nat.Prime (2 * j + 3))).card := by
    unfold oddPrimeMarginal
    rw [oddAntidiagonalFirsts_eq_image_range (by omega : 2 ≤ n)]
    have hn_sub : n - 2 = 105 * m + 1 := by omega
    rw [hn_sub, Finset.filter_image]
    exact Finset.card_image_of_injective _ (fun a b hab => by omega)
  let W := (Finset.range (105 * m)).filter (fun j => j % 3 ≠ 0 ∧ j % 5 ≠ 1 ∧ j % 7 ≠ 2)
  have hsub :
      (Finset.range (105 * m + 1)).filter (fun j => Nat.Prime (2 * j + 3)) ⊆
        Finset.range 3 ∪ W := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj_rg, hpr⟩
    have hj_lt : j < 105 * m + 1 := Finset.mem_range.mp hj_rg
    by_cases hj3 : j < 3
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hj3)
    · apply Finset.mem_union_right
      have hmod3 : j % 3 ≠ 0 := by
        intro h0
        have hdvd : 3 ∣ (2 * j + 3) := ⟨2 * (j / 3) + 1, by omega⟩
        rcases hpr.eq_one_or_self_of_dvd 3 hdvd with h1 | hself <;> omega
      have hmod5 : j % 5 ≠ 1 := by
        intro h1
        have hdvd : 5 ∣ (2 * j + 3) := ⟨2 * (j / 5) + 1, by omega⟩
        rcases hpr.eq_one_or_self_of_dvd 5 hdvd with h1' | hself <;> omega
      have hmod7 : j % 7 ≠ 2 := by
        intro h2
        have hdvd : 7 ∣ (2 * j + 3) := ⟨2 * (j / 7) + 1, by omega⟩
        rcases hpr.eq_one_or_self_of_dvd 7 hdvd with h1' | hself <;> omega
      have hj_ne_top : j ≠ 105 * m := fun htop => hmod3 (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmod3, hmod5, hmod7⟩
  have hW_eq :
      W = (Finset.range m ×ˢ wheelBlockSurvivingResidues).image
            (fun qr => 105 * qr.1 + qr.2) := by
    ext j
    simp only [W, wheelBlockSurvivingResidues, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hj_lt, hm3, hm5, hm7⟩
      refine ⟨(j / 105, j % 105), ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩⟩, by omega⟩
    · rintro ⟨⟨q, r⟩, ⟨hq, ⟨hr, hm3, hm5, hm7⟩⟩, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
  have hW_card : W.card = 48 * m := by
    rw [hW_eq, Finset.card_image_of_injOn]
    · rw [Finset.card_product, Finset.card_range, wheelBlockSurvivingResidues_card]
      ring
    · intro a ha b hb hab
      dsimp only at hab
      have ha_r : a.2 < 105 :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp ha).2).1
      have hb_r : b.2 < 105 :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hb).2).1
      exact Prod.ext (by omega) (by omega)
  have hcard_le : oddPrimeMarginal (2 * n) ≤ 3 + 48 * m := by
    rw [hcard_eq]
    calc
      ((Finset.range (105 * m + 1)).filter (fun j => Nat.Prime (2 * j + 3))).card
          ≤ (Finset.range 3 ∪ W).card := Finset.card_le_card hsub
      _ ≤ (Finset.range 3).card + W.card := Finset.card_union_le _ _
      _ = 3 + 48 * m := by rw [Finset.card_range, hW_card]
  omega

/-- Membership and cardinality characterization of `initialOddSubset count`. -/
theorem mem_initialOddSubset_iff {count u : ℕ} :
    u ∈ initialOddSubset count ↔ Odd u ∧ 3 ≤ u ∧ u < 2 * count + 3 := by
  simp only [initialOddSubset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j + 1, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨k, rfl⟩, hlo, hhi⟩
    exact ⟨k - 1, by omega, by omega⟩

/-- Exact cardinality `(initialOddSubset count).card = count` and even upper step
`u + 2 ≤ 2 * count + 3` for every `u ∈ initialOddSubset count`. -/
theorem initialOddSubset_card_and_step (count : ℕ) :
    (initialOddSubset count).card = count ∧
    ∀ u ∈ initialOddSubset count, u + 2 ≤ 2 * count + 3 := by
  refine ⟨?_, ?_⟩
  · unfold initialOddSubset
    rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
    have hj_lt : j < count := Finset.mem_range.mp hj
    omega

/-- **Prime-Marginal-Preserving Qazaqzeh–Rawashdeh Shift Obstruction**:
For every `m ≥ 1`, let `n = 105 * m + 3` and `S = initialOddSubset (oddPrimeMarginal (2 * n))`.
Then across all three consecutive even targets `2(n - 1), 2n, 2(n + 1)`:
1. `S` matches the **exact true odd-prime marginal** `oddPrimeMarginal (2 * x)` and satisfies
   Qazaqzeh–Rawashdeh Lemma 2.4 equations (2)–(3) on all three `x ∈ {n - 1, n, n + 1}`;
2. The boundary pair `(3, 2x - 3)` lies in the `(Prime, Composite)` class `K_S(2x)` on all three
   levels (`3 ∈ S` and `(2x - 3) ∉ S`);
3. `S` has **zero Goldbach pairs** at all three levels:
   `qrPairCountG (2 * (n - 1)) S = 0`, `qrPairCountG (2 * n) S = 0`, and
   `qrPairCountG (2 * (n + 1)) S = 0`;
4. The four pointwise Qazaqzeh–Rawashdeh shift counts on `I_{2n}` evaluate to
   `(R_1, R_2, R_3, R_4) = (0, 0, 0, 1)`, directly refuting `R_3 = R_4`. -/
theorem qr_primeMarginal_preserving_shift_obstruction {m : ℕ} (hm : 1 ≤ m) :
    let n := 105 * m + 3
    let S := initialOddSubset (oddPrimeMarginal (2 * n))
    (∀ x ∈ ({n - 1, n, n + 1} : Finset ℕ),
      ((oddAntidiagonalFirsts (2 * x)).filter (· ∈ S)).card = oddPrimeMarginal (2 * x) ∧
      qrPairCountG (2 * x) S + qrPairCountH (2 * x) S = oddPrimeMarginal (2 * x) ∧
      qrPairCountD (2 * x) S + qrPairCountK (2 * x) S = (x - 2) - oddPrimeMarginal (2 * x) ∧
      3 ∈ S ∧ (2 * x - 3) ∉ S ∧ qrPairCountG (2 * x) S = 0) ∧
    qrShiftROne n S = 0 ∧
    qrShiftRTwo n S = 0 ∧
    qrShiftRThree n S = 0 ∧
    qrShiftRFour n S = 1 := by
  intro n S
  have hn_ge : 108 ≤ n := by omega
  let P := oddPrimeMarginal (2 * n)
  have hS_def : S = initialOddSubset P := rfl
  have hP_pos : 1 ≤ P := oddPrimeMarginal_pos (by omega)
  have hP_le : 2 * P ≤ n - 3 := two_mul_oddPrimeMarginal_le_wheel hm
  obtain ⟨hconst_lo, hconst_hi⟩ := oddPrimeMarginal_const_along_wheel_triple hm
  obtain ⟨hS_card, hS_step⟩ := initialOddSubset_card_and_step P
  have hthree_in : 3 ∈ S := by
    rw [hS_def, mem_initialOddSubset_iff]
    exact ⟨⟨1, rfl⟩, le_rfl, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx_cases : x = n - 1 ∨ x = n ∨ x = n + 1 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx
    have hx_bounds : n - 1 ≤ x ∧ x ≤ n + 1 := by
      rcases hx_cases with rfl | rfl | rfl <;> omega
    have hP_eq : oddPrimeMarginal (2 * x) = P := by
      rcases hx_cases with rfl | rfl | rfl
      · exact hconst_lo
      · rfl
      · exact hconst_hi
    have hfilt_eq : (oddAntidiagonalFirsts (2 * x)).filter (· ∈ S) = S := by
      ext u
      simp only [Finset.mem_filter, oddAntidiagonalFirsts, Finset.mem_Icc]
      constructor
      · exact fun h => h.2
      · intro huS
        have hu_iff := mem_initialOddSubset_iff.mp (hS_def ▸ huS)
        exact ⟨⟨⟨hu_iff.2.1, by omega⟩, hu_iff.1⟩, huS⟩
    have hmarg_card : ((oddAntidiagonalFirsts (2 * x)).filter (· ∈ S)).card = oddPrimeMarginal (2 * x) := by
      rw [hfilt_eq, hS_def, hS_card, hP_eq]
    obtain ⟨heq2, heq3⟩ := qr_lemma_marginal_identities (by omega : 2 ≤ x) S
    rw [hmarg_card] at heq2 heq3
    have hboundary_not : (2 * x - 3) ∉ S := by
      rw [hS_def, mem_initialOddSubset_iff]
      intro h
      omega
    have hG_zero : qrPairCountG (2 * x) S = 0 := by
      unfold qrPairCountG
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u huA
      rintro ⟨huS, hmuS⟩
      have hu_hi : u ≤ 2 * x - 3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp huA).1).2
      have h1 := hS_step u (hS_def ▸ huS)
      have h2 := hS_step (2 * x - u) (hS_def ▸ hmuS)
      omega
    exact ⟨hmarg_card, heq2, heq3, hthree_in, hboundary_not, hG_zero⟩
  · -- `qrShiftROne n S = 0`
    unfold qrShiftROne
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u huA
    rintro ⟨huS, _, hmu2S, _⟩
    have hu_hi : u ≤ 2 * n - 5 := (Finset.mem_Icc.mp (Finset.mem_filter.mp huA).1).2
    have h1 := hS_step u (hS_def ▸ huS)
    have h2 := hS_step (2 * n - u - 2) (hS_def ▸ hmu2S)
    omega
  · -- `qrShiftRTwo n S = 0`
    unfold qrShiftRTwo
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u huA
    rintro ⟨hu_not, _, _, hu2_in⟩
    rcases Finset.mem_filter.mp huA with ⟨huIcc, huOdd⟩
    have hu_lo : 3 ≤ u := (Finset.mem_Icc.mp huIcc).1
    have hu2_lt : u + 2 < 2 * P + 3 :=
      (mem_initialOddSubset_iff.mp (hS_def ▸ hu2_in)).2.2
    have hu_in : u ∈ S := by
      rw [hS_def, mem_initialOddSubset_iff]
      exact ⟨huOdd, hu_lo, by omega⟩
    exact hu_not hu_in
  · -- `qrShiftRThree n S = 0`
    unfold qrShiftRThree
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u huA
    rintro ⟨huS, hmuS, _, _⟩
    have hu_hi : u ≤ 2 * n - 5 := (Finset.mem_Icc.mp (Finset.mem_filter.mp huA).1).2
    have h1 := hS_step u (hS_def ▸ huS)
    have h2 := hS_step (2 * n - u) (hS_def ▸ hmuS)
    omega
  · -- `qrShiftRFour n S = 1`
    unfold qrShiftRFour
    have hsing :
        (oddAdjacentFirsts n).filter
          (fun u => (2 * n - u) ∉ S ∧ (2 * n - u - 2) ∉ S ∧ (u + 2) ∉ S ∧ u ∈ S) =
          {2 * P + 1} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton, oddAdjacentFirsts, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hu_lo, _⟩, huOdd⟩, _, _, hu2_not, hu_in⟩
        have h1 := hS_step u (hS_def ▸ hu_in)
        have hu2_odd : Odd (u + 2) := by
          rcases huOdd with ⟨k, rfl⟩
          exact ⟨k + 1, by omega⟩
        have hu2_ge : 2 * P + 3 ≤ u + 2 := by
          by_contra hlt
          apply hu2_not
          rw [hS_def, mem_initialOddSubset_iff]
          exact ⟨hu2_odd, by omega, by omega⟩
        omega
      · rintro rfl
        have hodd_max : Odd (2 * P + 1) := ⟨P, rfl⟩
        refine ⟨⟨⟨by omega, by omega⟩, hodd_max⟩, ?_, ?_, ?_, ?_⟩
        · rw [hS_def, mem_initialOddSubset_iff]; intro h; omega
        · rw [hS_def, mem_initialOddSubset_iff]; intro h; omega
        · rw [hS_def, mem_initialOddSubset_iff]; intro h; omega
        · rw [hS_def, mem_initialOddSubset_iff]
          exact ⟨hodd_max, by omega, by omega⟩
    rw [hsing, Finset.card_singleton]

/-- Unordered `ValidShiftTransitionSystem` witness preserving the exact positive true odd-prime
marginals `pcCount = oddPrimeMarginal (2 * n) ≥ 1` and `pcNext = oddPrimeMarginal (2 * n + 2) ≥ 1`
while maintaining `ppCount = 0` and `ppNext = 0` along `n = 105 * m + 3` (`m ≥ 1`). -/
theorem primeMarginal_zero_goldbach_valid_shift_transition {m : ℕ} (hm : 1 ≤ m) :
    let n := 105 * m + 3
    ∃ sys : ValidShiftTransitionSystem ((n - 1) / 2) (n / 2),
      sys.ppCount = 0 ∧
      sys.ppNext = 0 ∧
      sys.pcCount = oddPrimeMarginal (2 * n) ∧
      sys.pcNext = oddPrimeMarginal (2 * (n + 1)) ∧
      1 ≤ sys.pcCount := by
  intro n
  have hn_ge : 108 ≤ n := by omega
  let P := oddPrimeMarginal (2 * n)
  have hP_pos : 1 ≤ P := oddPrimeMarginal_pos (by omega)
  have hP_le : 2 * P ≤ n - 3 := two_mul_oddPrimeMarginal_le_wheel hm
  have hP_next : oddPrimeMarginal (2 * (n + 1)) = P :=
    (oddPrimeMarginal_const_along_wheel_triple hm).2
  refine ⟨{
    ppCount := 0
    pcCount := P
    ccCount := (n - 1) / 2 - P
    ppNext := 0
    pcNext := P
    ccNext := n / 2 - P
    transPPtoPC := 0
    transPCtoPP := 0
    transPCtoCC := 0
    transCCtoPC := 0
    boundaryPP := 0
    boundaryPC := 0
    boundaryCC := n / 2 - (n - 1) / 2
    total_curr := by omega
    total_next := by omega
    boundary_sum := by omega
    cap_pp := by omega
    cap_pc := by omega
    cap_cc := by omega
    evol_pp := by omega
    evol_pc := by omega
    evol_cc := by omega
  }, rfl, rfl, rfl, hP_next.symm, hP_pos⟩

/-- No odd prime `p ∈ [3, cutoff]` divides `oddPrimorial cutoff + 1`. -/
theorem not_dvd_oddPrimorial_succ_of_mem {cutoff p : ℕ}
    (hmem : p ∈ Finset.Icc 3 cutoff) (hp : Nat.Prime p) :
    ¬ (p ∣ oddPrimorial cutoff + 1) := by
  intro hdvd
  have hp_filt : p ∈ (Finset.Icc 3 cutoff).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨hmem, hp⟩
  have hp_prod : p ∣ oddPrimorial cutoff :=
    Finset.dvd_prod_of_mem _ hp_filt
  have hp_one : p ∣ 1 := (Nat.dvd_add_right hp_prod).mp hdvd
  exact hp.not_dvd_one hp_one

/-- At `halfM = oddPrimorial cutoff + 1`, every odd prime local factor up to `cutoff` drops out,
collapsing `truncatedSingularSeries cutoff (oddPrimorial cutoff + 1)` to `2`. -/
theorem truncatedSingularSeries_oddPrimorial_succ (cutoff : ℕ) :
    truncatedSingularSeries cutoff (oddPrimorial cutoff + 1) = 2 := by
  unfold truncatedSingularSeries
  have hemp :
      (Finset.Icc 3 cutoff).filter (fun p => Nat.Prime p ∧ p ∣ oddPrimorial cutoff + 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp_mem
    rintro ⟨hp_prime, hp_dvd⟩
    exact not_dvd_oddPrimorial_succ_of_mem hp_mem hp_prime hp_dvd
  rw [hemp, Finset.prod_empty, mul_one]

/-- At `halfM = oddPrimorial cutoff`, every odd prime up to `cutoff` contributes its full local
enhancement factor `(p - 1) / (p - 2)`. -/
theorem truncatedSingularSeries_oddPrimorial_eq (cutoff : ℕ) :
    truncatedSingularSeries cutoff (oddPrimorial cutoff) =
      2 * ∏ p ∈ (Finset.Icc 3 cutoff).filter Nat.Prime,
        (((p - 1 : ℕ) : ℚ) / ((p - 2 : ℕ) : ℚ)) := by
  unfold truncatedSingularSeries
  congr 1
  apply Finset.prod_congr
  · ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmem, hp, _⟩
      exact ⟨hmem, hp⟩
    · rintro ⟨hmem, hp⟩
      exact ⟨hmem, hp, Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hmem, hp⟩)⟩
  · intro _ _
    rfl

/-- Elementary dyadic lower bound on the odd harmonic partial sum:
`1 + steps / 4 ≤ ∑_{j < 2^steps} 1 / (2j + 1)`. -/
theorem odd_harmonic_dyadic_lower_bound (steps : ℕ) :
    (1 : ℚ) + (steps : ℚ) / 4 ≤
      ∑ j ∈ Finset.range (2 ^ steps), (1 : ℚ) / (2 * (j : ℚ) + 1) := by
  induction steps with
  | zero =>
      simp
  | succ steps ih =>
      have hpow : 2 ^ (steps + 1) = 2 ^ steps + 2 ^ steps := by
        rw [pow_succ]
        omega
      rw [hpow, Finset.sum_range_add]
      have htail :
          (1 : ℚ) / 4 ≤
            ∑ k ∈ Finset.range (2 ^ steps),
              (1 : ℚ) / (2 * ((2 ^ steps + k : ℕ) : ℚ) + 1) := by
        have hterm :
            ∀ k ∈ Finset.range (2 ^ steps),
              (1 : ℚ) / (4 * ((2 ^ steps : ℕ) : ℚ)) ≤
                (1 : ℚ) / (2 * ((2 ^ steps + k : ℕ) : ℚ) + 1) := by
          intro k hk
          have hk_lt : k < 2 ^ steps := Finset.mem_range.mp hk
          have hpos : (0 : ℚ) < 2 * ((2 ^ steps + k : ℕ) : ℚ) + 1 := by positivity
          have hub_nat : 2 * (2 ^ steps + k) + 1 ≤ 4 * 2 ^ steps := by omega
          have hub : (2 * ((2 ^ steps + k : ℕ) : ℚ) + 1) ≤ 4 * ((2 ^ steps : ℕ) : ℚ) := by
            exact_mod_cast hub_nat
          exact one_div_le_one_div_of_le hpos hub
        have hsum_le := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
        have hpow_ne : (((2 ^ steps : ℕ) : ℚ)) ≠ 0 := by positivity
        have hconst :
            ((2 ^ steps : ℕ) : ℚ) * ((1 : ℚ) / (4 * ((2 ^ steps : ℕ) : ℚ))) = (1 : ℚ) / 4 := by
          field_simp [hpow_ne]
        linarith
      have hstep_cast : ((steps + 1 : ℕ) : ℚ) = (steps : ℚ) + 1 := by push_cast; ring
      linarith

/-- For every integer `p ≥ 3` and every `horizon : ℕ`, the finite geometric sum
`∑_{e ≤ horizon} p^{-e}` is bounded above by the singular-series factor `(p - 1) / (p - 2)`. -/
theorem prime_factor_ratio_ge_geom_sum {p : ℕ} (hp : 3 ≤ p) (horizon : ℕ) :
    (∑ e ∈ Finset.range (horizon + 1), (1 : ℚ) / ((p : ℚ) ^ e)) ≤
      (((p - 1 : ℕ) : ℚ) / ((p - 2 : ℕ) : ℚ)) := by
  have hp_sub_one : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    have h1 : 1 ≤ p := by omega
    exact Nat.cast_sub h1
  have hp_sub_two : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
    have h2 : 2 ≤ p := by omega
    exact Nat.cast_sub h2
  rw [hp_sub_one, hp_sub_two]
  have hp_gt_two : (2 : ℚ) < (p : ℚ) := by
    have hlt : 2 < p := by omega
    exact_mod_cast hlt
  have hgeom_id :
      ∀ h : ℕ,
        ((p : ℚ) - 1) * (∑ e ∈ Finset.range (h + 1), (1 : ℚ) / ((p : ℚ) ^ e)) =
          (p : ℚ) - (1 : ℚ) / ((p : ℚ) ^ h) := by
    intro h
    induction h with
    | zero =>
        simp
    | succ h ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hp_ne : (p : ℚ) ≠ 0 := by linarith
        have hpow_ne : ((p : ℚ) ^ h) ≠ 0 := pow_ne_zero h hp_ne
        rw [pow_succ]
        field_simp [hp_ne, hpow_ne]
        ring
  have hmul_le :
      ((p : ℚ) - 1) * (∑ e ∈ Finset.range (horizon + 1), (1 : ℚ) / ((p : ℚ) ^ e)) ≤ (p : ℚ) := by
    rw [hgeom_id horizon]
    have hnonneg : (0 : ℚ) ≤ (1 : ℚ) / ((p : ℚ) ^ horizon) := by positivity
    linarith
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hp2_pos : (0 : ℚ) < (p : ℚ) - 2 := by linarith
  have hle_first :
      (∑ e ∈ Finset.range (horizon + 1), (1 : ℚ) / ((p : ℚ) ^ e)) ≤
        (p : ℚ) / ((p : ℚ) - 1) := by
    rw [le_div_iff₀' hp1_pos]
    exact hmul_le
  have hle_second : (p : ℚ) / ((p : ℚ) - 1) ≤ ((p : ℚ) - 1) / ((p : ℚ) - 2) := by
    rw [div_le_div_iff₀ hp1_pos hp2_pos]
    nlinarith
  exact le_trans hle_first hle_second

/-- Finite smooth-number reciprocal sum bounded above by the product of truncated prime-power
geometric series over any finite set of primes `S`. -/
theorem smooth_reciprocal_sum_le_prod_geom (horizon : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ n ∈ (Finset.Icc 1 horizon).filter (fun n => n.primeFactors ⊆ S), (1 : ℚ) / (n : ℚ)) ≤
      ∏ p ∈ S, (∑ e ∈ Finset.range (horizon + 1), (1 : ℚ) / ((p : ℚ) ^ e)) := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      have hsub :
          (Finset.Icc 1 horizon).filter (fun n => n.primeFactors ⊆ (∅ : Finset ℕ)) ⊆ {1} := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty] at hn
        rw [Finset.mem_singleton]
        by_contra hne
        have hgt : 1 < n := by omega
        have hmin_prime : Nat.Prime n.minFac := Nat.minFac_prime hne
        have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hmem : n.minFac ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hmin_prime, hmin_dvd, by omega⟩
        rw [hn.2] at hmem
        exact Finset.notMem_empty _ hmem
      calc
        (∑ n ∈ (Finset.Icc 1 horizon).filter (fun n => n.primeFactors ⊆ (∅ : Finset ℕ)),
            (1 : ℚ) / (n : ℚ))
            ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℚ) / (n : ℚ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hsub
              intro n _ _
              positivity
        _ = 1 := by simp
  | @insert p S hp_not ih =>
      have hp : Nat.Prime p := hS p (Finset.mem_insert_self p S)
      have hS_sub : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp_not]
      let T_ins := (Finset.Icc 1 horizon).filter (fun n => n.primeFactors ⊆ insert p S)
      let T_prev := (Finset.Icc 1 horizon).filter (fun m => m.primeFactors ⊆ S)
      let decomp : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
      have hdecomp_eq : ∀ n ∈ T_ins, p ^ (decomp n).1 * (decomp n).2 = n := by
        intro n _
        exact Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hdecomp_mem : ∀ n ∈ T_ins, decomp n ∈ Finset.range (horizon + 1) ×ˢ T_prev := by
        intro n hn
        have hn_icc : 1 ≤ n ∧ n ≤ horizon := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1)
        have hn_sub : n.primeFactors ⊆ insert p S := (Finset.mem_filter.mp hn).2
        have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
        have hpow_le : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) hdvd
        have hexp_lt : n.factorization p < p ^ (n.factorization p) :=
          Nat.lt_pow_self hp.one_lt
        have hexp_mem : (decomp n).1 ∈ Finset.range (horizon + 1) := by
          rw [Finset.mem_range]
          dsimp [decomp]
          omega
        have hm_pos : 1 ≤ (decomp n).2 := by
          dsimp [decomp]
          exact Nat.div_pos hpow_le (pow_pos hp.pos _)
        have hm_le : (decomp n).2 ≤ horizon := by
          dsimp [decomp]
          exact le_trans (Nat.div_le_self n _) hn_icc.2
        have hm_not_dvd : ¬ (p ∣ (decomp n).2) := by
          dsimp [decomp]
          exact Nat.not_dvd_ordCompl hp (by omega)
        have hm_pf : (decomp n).2.primeFactors ⊆ S := by
          intro q hq
          have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
          have hq_dvd_m : q ∣ (decomp n).2 := Nat.dvd_of_mem_primeFactors hq
          have hm_dvd_n : (decomp n).2 ∣ n := Nat.div_dvd_of_dvd hdvd
          have hq_mem_n : q ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_m hm_dvd_n, by omega⟩
          have hq_ins : q ∈ insert p S := hn_sub hq_mem_n
          rcases Finset.mem_insert.mp hq_ins with rfl | hqS
          · exact False.elim (hm_not_dvd hq_dvd_m)
          · exact hqS
        exact Finset.mem_product.mpr ⟨hexp_mem, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pf⟩⟩
      have hdecomp_inj : Set.InjOn decomp (T_ins : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ hEq
        have h1 := hdecomp_eq n₁ hn₁
        have h2 := hdecomp_eq n₂ hn₂
        rw [← h1, ← h2, hEq]
      have hterm_eq :
          ∀ n ∈ T_ins,
            (1 : ℚ) / (n : ℚ) =
              ((1 : ℚ) / ((p : ℚ) ^ (decomp n).1)) * ((1 : ℚ) / (((decomp n).2 : ℕ) : ℚ)) := by
        intro n hn
        have hmul := hdecomp_eq n hn
        conv_lhs => rw [← hmul]
        push_cast
        rw [one_div_mul_one_div]
      calc
        (∑ n ∈ T_ins, (1 : ℚ) / (n : ℚ))
            = ∑ n ∈ T_ins,
                ((1 : ℚ) / ((p : ℚ) ^ (decomp n).1)) *
                  ((1 : ℚ) / (((decomp n).2 : ℕ) : ℚ)) :=
              Finset.sum_congr rfl hterm_eq
        _ = ∑ em ∈ T_ins.image decomp,
              ((1 : ℚ) / ((p : ℚ) ^ em.1)) * ((1 : ℚ) / ((em.2 : ℕ) : ℚ)) := by
              rw [Finset.sum_image hdecomp_inj]
        _ ≤ ∑ em ∈ Finset.range (horizon + 1) ×ˢ T_prev,
              ((1 : ℚ) / ((p : ℚ) ^ em.1)) * ((1 : ℚ) / ((em.2 : ℕ) : ℚ)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro em hem
                rcases Finset.mem_image.mp hem with ⟨n, hn, rfl⟩
                exact hdecomp_mem n hn
              · intro em _ _
                positivity
        _ = (∑ e ∈ Finset.range (horizon + 1), (1 : ℚ) / ((p : ℚ) ^ e)) *
              (∑ m ∈ T_prev, (1 : ℚ) / (m : ℚ)) := by
              rw [Finset.sum_product, Finset.sum_mul]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.mul_sum]
        _ ≤ (∑ e ∈ Finset.range (horizon + 1), (1 : ℚ) / ((p : ℚ) ^ e)) *
              (∏ q ∈ S, (∑ e ∈ Finset.range (horizon + 1), (1 : ℚ) / ((q : ℚ) ^ e))) := by
              apply mul_le_mul_of_nonneg_left (ih hS_sub)
              apply Finset.sum_nonneg
              intro e _
              positivity

/-- Every odd integer `2 * j + 1 ≤ cutoff` has all of its prime factors in
`(Finset.Icc 3 cutoff).filter Nat.Prime`. -/
theorem odd_up_to_primeFactors_subset {cutoff j : ℕ} (hle : 2 * j + 1 ≤ cutoff) :
    (2 * j + 1).primeFactors ⊆ (Finset.Icc 3 cutoff).filter Nat.Prime := by
  intro p hp
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ 2 * j + 1 := Nat.dvd_of_mem_primeFactors hp
  have hp_le : p ≤ 2 * j + 1 := Nat.le_of_dvd (by omega) hp_dvd
  have hp_ne_two : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    omega
  have hp_ge_three : 3 ≤ p := by
    have hge2 : 2 ≤ p := hp_prime.two_le
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge_three, le_trans hp_le hle⟩, hp_prime⟩

/-- Explicit quantitative lower bound on the adjacent singular-series ratio at `cutoff = 2^(steps + 1)`:
`1 + steps / 4 ≤ 𝔖_Y(2 N_Y) / 𝔖_Y(2 N_Y + 2)`. -/
theorem truncatedSingularSeries_adjacent_ratio_ge_dyadic (steps : ℕ) :
    (1 : ℚ) + (steps : ℚ) / 4 ≤
      truncatedSingularSeries (2 ^ (steps + 1)) (oddPrimorial (2 ^ (steps + 1))) /
        truncatedSingularSeries (2 ^ (steps + 1)) (oddPrimorial (2 ^ (steps + 1)) + 1) := by
  let cutoff := 2 ^ (steps + 1)
  let primesSet := (Finset.Icc 3 cutoff).filter Nat.Prime
  rw [truncatedSingularSeries_oddPrimorial_eq, truncatedSingularSeries_oddPrimorial_succ]
  have hcancel :
      (2 * ∏ p ∈ primesSet, (((p - 1 : ℕ) : ℚ) / ((p - 2 : ℕ) : ℚ))) / (2 : ℚ) =
        ∏ p ∈ primesSet, (((p - 1 : ℕ) : ℚ) / ((p - 2 : ℕ) : ℚ)) := by
    ring
  rw [hcancel]
  have hprod_ge :
      (∏ p ∈ primesSet, (∑ e ∈ Finset.range (cutoff + 1), (1 : ℚ) / ((p : ℚ) ^ e))) ≤
        ∏ p ∈ primesSet, (((p - 1 : ℕ) : ℚ) / ((p - 2 : ℕ) : ℚ)) := by
    have hgen :
        ∀ S : Finset ℕ, S ⊆ primesSet →
          (∏ p ∈ S, (∑ e ∈ Finset.range (cutoff + 1), (1 : ℚ) / ((p : ℚ) ^ e))) ≤
            ∏ p ∈ S, (((p - 1 : ℕ) : ℚ) / ((p - 2 : ℕ) : ℚ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro _
          simp
      | @insert q S hq_not ihS =>
          intro hsub
          rw [Finset.prod_insert hq_not, Finset.prod_insert hq_not]
          have hq_mem : q ∈ primesSet := hsub (Finset.mem_insert_self q S)
          have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).1
          have hq_le := prime_factor_ratio_ge_geom_sum hq3 cutoff
          have hS_le := ihS (fun x hx => hsub (Finset.mem_insert_of_mem hx))
          have hq_rat_nonneg : (0 : ℚ) ≤ (((q - 1 : ℕ) : ℚ) / ((q - 2 : ℕ) : ℚ)) := by positivity
          have hS_prod_nonneg :
              (0 : ℚ) ≤ ∏ p ∈ S, (∑ e ∈ Finset.range (cutoff + 1), (1 : ℚ) / ((p : ℚ) ^ e)) := by
            clear ihS hsub hS_le hq_not
            induction S using Finset.induction_on with
            | empty => simp
            | @insert r T hr_not ihT =>
                rw [Finset.prod_insert hr_not]
                apply mul_nonneg
                · apply Finset.sum_nonneg
                  intro e _
                  positivity
                · exact ihT
          exact mul_le_mul hq_le hS_le hS_prod_nonneg hq_rat_nonneg
    exact hgen primesSet (Finset.Subset.refl _)
  have hsmooth :=
    smooth_reciprocal_sum_le_prod_geom cutoff primesSet
      (fun p hp => (Finset.mem_filter.mp hp).2)
  let oddImage := (Finset.range (2 ^ steps)).image (fun j => 2 * j + 1)
  have hodd_sub :
      oddImage ⊆ (Finset.Icc 1 cutoff).filter (fun n => n.primeFactors ⊆ primesSet) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
    have hj_lt : j < 2 ^ steps := Finset.mem_range.mp hj
    have hle : 2 * j + 1 ≤ cutoff := by
      dsimp [cutoff]
      rw [pow_succ]
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, odd_up_to_primeFactors_subset hle⟩
  have hodd_inj : Set.InjOn (fun j : ℕ => 2 * j + 1) (Finset.range (2 ^ steps) : Set ℕ) := by
    intro j₁ _ j₂ _ hEq
    dsimp at hEq
    omega
  have hodd_sum :
      (∑ j ∈ Finset.range (2 ^ steps), (1 : ℚ) / (2 * (j : ℚ) + 1)) ≤
        ∑ n ∈ (Finset.Icc 1 cutoff).filter (fun n => n.primeFactors ⊆ primesSet),
          (1 : ℚ) / (n : ℚ) := by
    calc
      (∑ j ∈ Finset.range (2 ^ steps), (1 : ℚ) / (2 * (j : ℚ) + 1))
          = ∑ j ∈ Finset.range (2 ^ steps), (1 : ℚ) / ((2 * j + 1 : ℕ) : ℚ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            push_cast
            rfl
      _ = ∑ n ∈ oddImage, (1 : ℚ) / (n : ℚ) := by
            rw [Finset.sum_image hodd_inj]
      _ ≤ ∑ n ∈ (Finset.Icc 1 cutoff).filter (fun n => n.primeFactors ⊆ primesSet),
            (1 : ℚ) / (n : ℚ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hodd_sub
            intro n _ _
            positivity
  exact le_trans (odd_harmonic_dyadic_lower_bound steps) (le_trans hodd_sum (le_trans hsmooth hprod_ge))

/-- The adjacent even-shift singular-series jump `𝔖_Y(2 N_Y) / 𝔖_Y(2 N_Y + 2)` is unbounded as
the prime cutoff grows, refuting any uniform adjacent-shift transition ratio hypothesis. -/
theorem truncatedSingularSeries_adjacent_jump_unbounded (bound : ℚ) :
    ∃ cutoff : ℕ,
      bound <
        truncatedSingularSeries cutoff (oddPrimorial cutoff) /
          truncatedSingularSeries cutoff (oddPrimorial cutoff + 1) := by
  obtain ⟨steps, hsteps⟩ := exists_nat_gt (4 * bound)
  refine ⟨2 ^ (steps + 1), ?_⟩
  have hlt : bound < (1 : ℚ) + (steps : ℚ) / 4 := by linarith
  exact lt_of_lt_of_le hlt (truncatedSingularSeries_adjacent_ratio_ge_dyadic steps)

/-! ## Titchmarsh Hyperbola Rough-Semiprime Elimination and Balanced-Triple Nullspace -/

/-- Partition of `titchmarshHyperbolaDefect cutoff n` into upper minus lower divisor counts. -/
theorem titchmarshHyperbolaDefect_eq_high_sub_low (cutoff n : ℕ) :
    titchmarshHyperbolaDefect cutoff n =
      (((n.divisors.filter (fun u => cutoff < u)).card : ℤ) -
        ((n.divisors.filter (fun u => u ≤ cutoff)).card : ℤ)) := by
  unfold titchmarshHyperbolaDefect
  have hcard :
      n.divisors.card =
        (n.divisors.filter (fun u => u ≤ cutoff)).card +
          (n.divisors.filter (fun u => cutoff < u)).card := by
    have hnot := Finset.card_filter_add_card_filter_not (s := n.divisors) (fun u => u ≤ cutoff)
    have hneg :
        n.divisors.filter (fun u => ¬ u ≤ cutoff) = n.divisors.filter (fun u => cutoff < u) := by
      ext u
      simp only [Finset.mem_filter, not_le]
    rw [hneg] at hnot
    exact hnot.symm
  omega

/-- Exact middle-divisor representation of the Titchmarsh hyperbola defect above `cutoff^2`:
for `cutoff * cutoff < n`, `Δ_D(n) = #{w ∣ n : cutoff < w ∧ cutoff < n / w}`. -/
theorem titchmarshHyperbolaDefect_eq_middleDivisors_card {cutoff n : ℕ}
    (hgt : cutoff * cutoff < n) :
    titchmarshHyperbolaDefect cutoff n =
      (((n.divisors.filter (fun w => cutoff < w ∧ cutoff < n / w)).card : ℤ)) := by
  rw [titchmarshHyperbolaDefect_eq_high_sub_low]
  let low := n.divisors.filter (fun u => u ≤ cutoff)
  let high := n.divisors.filter (fun w => cutoff < w)
  let highPaired := n.divisors.filter (fun w => cutoff < w ∧ n / w ≤ cutoff)
  let middle := n.divisors.filter (fun w => cutoff < w ∧ cutoff < n / w)
  have hn_ne : n ≠ 0 := by omega
  have hsplit : high.card = highPaired.card + middle.card := by
    have hdisj : Disjoint highPaired middle := by
      rw [Finset.disjoint_filter]
      intro w _ h1 h2
      omega
    have hunion : highPaired ∪ middle = high := by
      ext w
      simp only [highPaired, middle, high, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hw, h1, _⟩ | ⟨hw, h1, _⟩) <;> exact ⟨hw, h1⟩
      · rintro ⟨hw, h1⟩
        by_cases hle : n / w ≤ cutoff
        · exact Or.inl ⟨hw, h1, hle⟩
        · exact Or.inr ⟨hw, h1, Nat.lt_of_not_le hle⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hbij : low.card = highPaired.card := by
    apply Finset.card_bij' (fun u _ => n / u) (fun w _ => n / w)
    · intro u hu
      have hu_div : u ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu).1
      have hu_le : u ≤ cutoff := (Finset.mem_filter.mp hu).2
      have hdiv_mem : n / u ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hu_div, hn_ne⟩
      have hdiv_gt : cutoff < n / u := by
        by_contra hnot_gt
        have hdiv_le : n / u ≤ cutoff := Nat.le_of_not_lt hnot_gt
        have hmul_le : u * (n / u) ≤ cutoff * cutoff := Nat.mul_le_mul hu_le hdiv_le
        rw [Nat.mul_div_cancel' hu_div] at hmul_le
        omega
      have hback : n / (n / u) = u := Nat.div_div_self hu_div hn_ne
      refine Finset.mem_filter.mpr ⟨hdiv_mem, hdiv_gt, ?_⟩
      rw [hback]
      exact hu_le
    · intro w hw
      have hw_div : w ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hw).1
      have hw_le : n / w ≤ cutoff := (Finset.mem_filter.mp hw).2.2
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hw_div, hn_ne⟩, hw_le⟩
    · intro u hu
      have hu_div : u ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu).1
      exact Nat.div_div_self hu_div hn_ne
    · intro w hw
      have hw_div : w ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hw).1
      exact Nat.div_div_self hw_div hn_ne
  change (high.card : ℤ) - (low.card : ℤ) = (middle.card : ℤ)
  omega

/-- Pointwise nonnegativity of the Titchmarsh hyperbola defect for all `n > cutoff^2`. -/
theorem titchmarshHyperbolaDefect_nonneg_above_square {cutoff n : ℕ}
    (hgt : cutoff * cutoff < n) :
    0 ≤ titchmarshHyperbolaDefect cutoff n := by
  rw [titchmarshHyperbolaDefect_eq_middleDivisors_card hgt]
  exact Nat.cast_nonneg _

/-- Every prime `q > cutoff` (with `1 ≤ cutoff`) has zero Titchmarsh hyperbola defect. -/
theorem titchmarshHyperbolaDefect_prime_gt_eq_zero {cutoff q : ℕ}
    (hcut : 1 ≤ cutoff) (hq : Nat.Prime q) (hgt : cutoff < q) :
    titchmarshHyperbolaDefect cutoff q = 0 := by
  unfold titchmarshHyperbolaDefect
  rw [hq.divisors]
  have hne : (1 : ℕ) ≠ q := ne_of_lt (lt_of_le_of_lt hcut hgt)
  have hcard : ({1, q} : Finset ℕ).card = 2 := Finset.card_pair hne
  have hfilt : (({1, q} : Finset ℕ).filter (fun u => u ≤ cutoff)) = {1} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hle⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, hcut⟩
  rw [hcard, hfilt, Finset.card_singleton]
  norm_num

/-- Every rough semiprime `p * q` (with primes `p, q > cutoff`, including `p = q`) has strictly
positive Titchmarsh hyperbola defect `1 ≤ Δ_D(p * q)`. -/
theorem titchmarshHyperbolaDefect_rough_semiprime_pos {cutoff p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp_gt : cutoff < p) (hq_gt : cutoff < q) :
    1 ≤ titchmarshHyperbolaDefect cutoff (p * q) := by
  have hsq : cutoff * cutoff < p * q := Nat.mul_lt_mul'' hp_gt hq_gt
  rw [titchmarshHyperbolaDefect_eq_middleDivisors_card hsq]
  have hp_mem :
      p ∈ (p * q).divisors.filter (fun w => cutoff < w ∧ cutoff < (p * q) / w) := by
    refine Finset.mem_filter.mpr ⟨?_, hp_gt, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right p q, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    · rw [Nat.mul_div_right q hp.pos]
      exact hq_gt
  have hpos : 1 ≤ ((p * q).divisors.filter (fun w => cutoff < w ∧ cutoff < (p * q) / w)).card :=
    Finset.card_pos.mpr ⟨p, hp_mem⟩
  exact_mod_cast hpos

/-- Balanced-triple nullspace barrier: for distinct primes `p < q < r ≤ cutoff` whose pairwise
products satisfy `cutoff < p * q` (e.g. `(3, 5, 7)` at `cutoff = 10` with `n = 105 > 100`),
`p * q * r` has `titchmarshHyperbolaDefect cutoff (p * q * r) = 0`, mimicking a rough prime. -/
theorem titchmarshHyperbolaDefect_balanced_triple_eq_zero {cutoff p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpq : p < q) (hqr : q < r) (hr_le : r ≤ cutoff)
    (_hpq_gt : cutoff < p * q) (hsq : cutoff * cutoff < p * q * r) :
    titchmarshHyperbolaDefect cutoff (p * q * r) = 0 := by
  rw [titchmarshHyperbolaDefect_eq_middleDivisors_card hsq]
  suffices hemp :
      (p * q * r).divisors.filter (fun w => cutoff < w ∧ cutoff < (p * q * r) / w) = ∅ by
    rw [hemp, Finset.card_empty, Nat.cast_zero]
  rw [Finset.filter_eq_empty_iff]
  intro w hw
  rintro ⟨hw_gt, hquot_gt⟩
  have hw_dvd : w ∣ (p * q) * r := Nat.dvd_of_mem_divisors hw
  obtain ⟨u, d_r, hu_dvd, hdr_dvd, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hw_dvd
  obtain ⟨d_p, d_q, hdp_dvd, hdq_dvd, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hu_dvd
  have hdp_cases : d_p = 1 ∨ d_p = p := (Nat.dvd_prime hp).mp hdp_dvd
  have hdq_cases : d_q = 1 ∨ d_q = q := (Nat.dvd_prime hq).mp hdq_dvd
  have hdr_cases : d_r = 1 ∨ d_r = r := (Nat.dvd_prime hr).mp hdr_dvd
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hr_pos : 0 < r := hr.pos
  rcases hdp_cases with hdp | hdp <;>
    rcases hdq_cases with hdq | hdq <;>
    rcases hdr_cases with hdr | hdr <;>
    rw [hdp, hdq, hdr] at hw_gt hquot_gt
  · simp at hw_gt
    omega
  · simp at hw_gt
    omega
  · simp at hw_gt
    omega
  · have hdiv : p * q * r / (1 * q * r) = p := by
      have hrew : p * q * r = p * (1 * q * r) := by ring
      rw [hrew, Nat.mul_div_left p (by positivity)]
    rw [hdiv] at hquot_gt
    omega
  · simp at hw_gt
    omega
  · have hdiv : p * q * r / (p * 1 * r) = q := by
      have hrew : p * q * r = q * (p * 1 * r) := by ring
      rw [hrew, Nat.mul_div_left q (by positivity)]
    rw [hdiv] at hquot_gt
    omega
  · have hdiv : p * q * r / (p * q * 1) = r := by
      have hrew : p * q * r = r * (p * q * 1) := by ring
      rw [hrew, Nat.mul_div_left r (by positivity)]
    rw [hdiv] at hquot_gt
    omega
  · rw [Nat.div_self (by positivity)] at hquot_gt
    omega

/-! ## Two-Variable Joint-Parity Liouville Spoof and Exact Square-Convolution Identity -/

/-- `bigOmegaCount` vanishes at `1`. -/
theorem bigOmegaCount_one : bigOmegaCount 1 = 0 := by
  unfold bigOmegaCount
  simp

/-- `bigOmegaCount` equals `1` on every prime. -/
theorem bigOmegaCount_prime {p : ℕ} (hp : Nat.Prime p) : bigOmegaCount p = 1 := by
  unfold bigOmegaCount
  rw [hp.primeFactors, Finset.sum_singleton, hp.factorization_self]

/-- Complete additivity of `bigOmegaCount` on nonzero natural numbers. -/
theorem bigOmegaCount_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmegaCount (a * b) = bigOmegaCount a + bigOmegaCount b := by
  unfold bigOmegaCount
  simp only [← Nat.support_factorization]
  change ((a * b).factorization.sum fun _ e => e) =
    (a.factorization.sum fun _ e => e) + (b.factorization.sum fun _ e => e)
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

/-- `liouvilleParitySign 1 = 1`. -/
theorem liouvilleParitySign_one : liouvilleParitySign 1 = 1 := by
  simp [liouvilleParitySign, bigOmegaCount_one]

/-- `liouvilleParitySign p = -1` on every prime `p`. -/
theorem liouvilleParitySign_prime {p : ℕ} (hp : Nat.Prime p) :
    liouvilleParitySign p = -1 := by
  simp [liouvilleParitySign, hp.ne_zero, bigOmegaCount_prime hp]

/-- Complete multiplicativity of `liouvilleParitySign` on nonzero natural numbers. -/
theorem liouvilleParitySign_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liouvilleParitySign (a * b) = liouvilleParitySign a * liouvilleParitySign b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp [liouvilleParitySign, ha, hb, hab, bigOmegaCount_mul ha hb, pow_add]

/-- `liouvilleParitySign n ^ 2 = 1` for every `n ≠ 0`. -/
theorem liouvilleParitySign_sq_eq_one {n : ℕ} (hn : n ≠ 0) :
    liouvilleParitySign n * liouvilleParitySign n = 1 := by
  simp only [liouvilleParitySign, hn, ↓reduceIte]
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- For nonzero `a, b`, `jointParitySpoofWeight a b` lies in `[0, 2]`. -/
theorem jointParitySpoofWeight_bounds {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 ≤ jointParitySpoofWeight a b ∧ jointParitySpoofWeight a b ≤ 2 := by
  unfold jointParitySpoofWeight
  have ha_sq : liouvilleParitySign a * liouvilleParitySign a = 1 := liouvilleParitySign_sq_eq_one ha
  have hb_sq : liouvilleParitySign b * liouvilleParitySign b = 1 := liouvilleParitySign_sq_eq_one hb
  have hprod_sq :
      (liouvilleParitySign a * liouvilleParitySign b) *
        (liouvilleParitySign a * liouvilleParitySign b) = 1 := by
    calc
      (liouvilleParitySign a * liouvilleParitySign b) *
          (liouvilleParitySign a * liouvilleParitySign b)
          = (liouvilleParitySign a * liouvilleParitySign a) *
              (liouvilleParitySign b * liouvilleParitySign b) := by ring
      _ = 1 := by rw [ha_sq, hb_sq, mul_one]
  constructor <;> nlinarith

/-- Prime-pair annihilation: `jointParitySpoofWeight p q = 0` for all primes `p, q`. -/
theorem jointParitySpoofWeight_prime_prime_eq_zero {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    jointParitySpoofWeight p q = 0 := by
  unfold jointParitySpoofWeight
  rw [liouvilleParitySign_prime hp, liouvilleParitySign_prime hq]
  norm_num

/-- Chen `(1, 2)` amplification: `jointParitySpoofWeight p (q * r) = 2` and
`jointParitySpoofWeight (q * r) p = 2` for all primes `p, q, r`. -/
theorem jointParitySpoofWeight_prime_semiprime_eq_two {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r) :
    jointParitySpoofWeight p (q * r) = 2 ∧ jointParitySpoofWeight (q * r) p = 2 := by
  have hqr : liouvilleParitySign (q * r) = 1 := by
    rw [liouvilleParitySign_mul hq.ne_zero hr.ne_zero,
      liouvilleParitySign_prime hq, liouvilleParitySign_prime hr]
    norm_num
  unfold jointParitySpoofWeight
  rw [liouvilleParitySign_prime hp, hqr]
  norm_num

/-- Non-Chen odd-multiplicity witness: `jointParitySpoofWeight 3 81 = 2` even though `3` is prime
and `81 = 3^4` has `bigOmegaCount 81 = 4` prime factors counted with multiplicity. -/
theorem jointParitySpoofWeight_three_eightyOne_nonChen_witness :
    Nat.Prime 3 ∧ bigOmegaCount 81 = 4 ∧ jointParitySpoofWeight 3 81 = 2 := by
  have hthree : Nat.Prime 3 := by decide
  have hnine : (9 : ℕ) = 3 * 3 := by norm_num
  have heightyOne : (81 : ℕ) = 9 * 9 := by norm_num
  have homegaThree : bigOmegaCount 3 = 1 := bigOmegaCount_prime hthree
  have homegaNine : bigOmegaCount 9 = 2 := by
    rw [hnine, bigOmegaCount_mul (by decide) (by decide), homegaThree]
  have homegaEightyOne : bigOmegaCount 81 = 4 := by
    rw [heightyOne, bigOmegaCount_mul (by decide) (by decide), homegaNine]
  refine ⟨hthree, homegaEightyOne, ?_⟩
  unfold jointParitySpoofWeight liouvilleParitySign
  simp [homegaThree, homegaEightyOne]

/-- Unit arithmetic indicator `1_{n ≥ 1}` valued in `ℤ` (`0` at `n = 0`). -/
def posUnitInt (n : ℕ) : ℤ :=
  if n = 0 then 0 else 1

/-- Commutativity of `dirichletIntConvolution`. -/
theorem dirichletIntConvolution_comm (f g : ℕ → ℤ) (n : ℕ) :
    dirichletIntConvolution f g n = dirichletIntConvolution g f n := by
  unfold dirichletIntConvolution
  refine Finset.sum_bij' (fun uv _ => uv.swap) (fun uv _ => uv.swap) ?_ ?_ ?_ ?_ ?_
  · intro uv huv
    exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact (Nat.mem_divisorsAntidiagonal.mp huv).1,
       (Nat.mem_divisorsAntidiagonal.mp huv).2⟩
  · intro uv huv
    exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact (Nat.mem_divisorsAntidiagonal.mp huv).1,
       (Nat.mem_divisorsAntidiagonal.mp huv).2⟩
  · intro uv _
    exact Prod.swap_swap uv
  · intro uv _
    exact Prod.swap_swap uv
  · intro uv _
    simp [mul_comm]

/-- Associativity of `dirichletIntConvolution`. -/
theorem dirichletIntConvolution_assoc (f g h : ℕ → ℤ) (n : ℕ) :
    dirichletIntConvolution (dirichletIntConvolution f g) h n =
      dirichletIntConvolution f (dirichletIntConvolution g h) n := by
  by_cases hn : n = 0
  · subst hn
    simp [dirichletIntConvolution]
  unfold dirichletIntConvolution
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hsigL :
      (∑ uv ∈ Nat.divisorsAntidiagonal n,
        ∑ ab ∈ Nat.divisorsAntidiagonal uv.1, f ab.1 * g ab.2 * h uv.2) =
      ∑ x ∈ (Nat.divisorsAntidiagonal n).sigma (fun uv => Nat.divisorsAntidiagonal uv.1),
        f x.2.1 * g x.2.2 * h x.1.2 :=
    (Finset.sum_sigma (Nat.divisorsAntidiagonal n) (fun uv => Nat.divisorsAntidiagonal uv.1)
      (fun x => f x.2.1 * g x.2.2 * h x.1.2)).symm
  have hsigR :
      (∑ wz ∈ Nat.divisorsAntidiagonal n,
        ∑ cd ∈ Nat.divisorsAntidiagonal wz.2, f wz.1 * (g cd.1 * h cd.2)) =
      ∑ y ∈ (Nat.divisorsAntidiagonal n).sigma (fun wz => Nat.divisorsAntidiagonal wz.2),
        f y.1.1 * (g y.2.1 * h y.2.2) :=
    (Finset.sum_sigma (Nat.divisorsAntidiagonal n) (fun wz => Nat.divisorsAntidiagonal wz.2)
      (fun y => f y.1.1 * (g y.2.1 * h y.2.2))).symm
  rw [hsigL, hsigR]
  refine Finset.sum_bij'
    (fun x _ => ⟨(x.2.1, x.2.2 * x.1.2), (x.2.2, x.1.2)⟩)
    (fun y _ => ⟨(y.1.1 * y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨huv, hab⟩
    have huv_eq : x.1.1 * x.1.2 = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
    have hab_eq : x.2.1 * x.2.2 = x.1.1 := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hmul : x.2.1 * (x.2.2 * x.1.2) = n := by
      rw [← mul_assoc, hab_eq, huv_eq]
    have hbv_ne : x.2.2 * x.1.2 ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hmul
      exact hn hmul.symm
    exact Finset.mem_sigma.mpr
      ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hmul, hn⟩,
       Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hbv_ne⟩⟩
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨hwz, hcd⟩
    have hwz_eq : y.1.1 * y.1.2 = n := (Nat.mem_divisorsAntidiagonal.mp hwz).1
    have hcd_eq : y.2.1 * y.2.2 = y.1.2 := (Nat.mem_divisorsAntidiagonal.mp hcd).1
    have hmul : (y.1.1 * y.2.1) * y.2.2 = n := by
      rw [mul_assoc, hcd_eq, hwz_eq]
    have hwc_ne : y.1.1 * y.2.1 ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul] at hmul
      exact hn hmul.symm
    exact Finset.mem_sigma.mpr
      ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hmul, hn⟩,
       Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hwc_ne⟩⟩
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hab⟩
    have hab_eq : x.2.1 * x.2.2 = x.1.1 := (Nat.mem_divisorsAntidiagonal.mp hab).1
    rcases x with ⟨⟨u, v⟩, ⟨a, b⟩⟩
    dsimp at hab_eq ⊢
    rw [hab_eq]
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨_, hcd⟩
    have hcd_eq : y.2.1 * y.2.2 = y.1.2 := (Nat.mem_divisorsAntidiagonal.mp hcd).1
    rcases y with ⟨⟨w, z⟩, ⟨c, d⟩⟩
    dsimp at hcd_eq ⊢
    rw [hcd_eq]
  · intro x _
    dsimp
    ring

/-- `(1 * 1)(n) = τ(n)` in `ℤ`. -/
theorem dirichletIntConvolution_posUnitInt_eq_divisorCountInt (n : ℕ) :
    dirichletIntConvolution posUnitInt posUnitInt n = divisorCountInt n := by
  by_cases hn : n = 0
  · subst hn
    simp [dirichletIntConvolution, divisorCountInt]
  unfold dirichletIntConvolution divisorCountInt posUnitInt
  have hsum :
      (∑ uv ∈ Nat.divisorsAntidiagonal n,
        (if uv.1 = 0 then (0 : ℤ) else 1) * (if uv.2 = 0 then 0 else 1)) =
        ∑ _uv ∈ Nat.divisorsAntidiagonal n, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun uv huv => ?_
    have huv_eq : uv.1 * uv.2 = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
    have hfst : uv.1 ≠ 0 := fun h0 => hn (by rw [← huv_eq, h0, zero_mul])
    have hsnd : uv.2 ≠ 0 := fun h0 => hn (by rw [← huv_eq, h0, mul_zero])
    simp [hfst, hsnd]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Nat.divisorsAntidiagonal n).card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  rw [hcard]

/-- `(λ * λ)(n) = λ(n) · τ(n)` in `ℤ`. -/
theorem dirichletIntConvolution_liouville_self_eq_twistedDivisor (n : ℕ) :
    dirichletIntConvolution liouvilleParitySign liouvilleParitySign n =
      liouvilleParitySign n * divisorCountInt n := by
  by_cases hn : n = 0
  · subst hn
    simp [dirichletIntConvolution, liouvilleParitySign, divisorCountInt]
  unfold dirichletIntConvolution divisorCountInt
  have hsum :
      (∑ uv ∈ Nat.divisorsAntidiagonal n,
        liouvilleParitySign uv.1 * liouvilleParitySign uv.2) =
        ∑ _uv ∈ Nat.divisorsAntidiagonal n, liouvilleParitySign n := by
    refine Finset.sum_congr rfl fun uv huv => ?_
    have huv_eq : uv.1 * uv.2 = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
    have hfst : uv.1 ≠ 0 := fun h0 => hn (by rw [← huv_eq, h0, zero_mul])
    have hsnd : uv.2 ≠ 0 := fun h0 => hn (by rw [← huv_eq, h0, mul_zero])
    rw [← liouvilleParitySign_mul hfst hsnd, huv_eq]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Nat.divisorsAntidiagonal n).card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  rw [hcard, mul_comm]

/-- Prime-power extraction characterization of `IsSquare (p ^ e * k)` when `¬ (p ∣ k)`. -/
theorem isSquare_mul_prime_pow_iff {p e k : ℕ}
    (hp : Nat.Prime p) (hk_ne : k ≠ 0) (hnot_dvd : ¬ (p ∣ k)) :
    IsSquare (p ^ e * k) ↔ Even e ∧ IsSquare k := by
  constructor
  · rintro ⟨r, hr⟩
    have hn_ne : p ^ e * k ≠ 0 := mul_ne_zero (pow_ne_zero e hp.ne_zero) hk_ne
    have hr_ne : r ≠ 0 := fun h0 => hn_ne (by rw [hr, h0, zero_mul])
    have hk_fac : k.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnot_dvd
    have hlhs_fac : (p ^ e * k).factorization p = e := by
      rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hk_ne, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same, hk_fac, add_zero]
    have hrhs_fac : (r * r).factorization p = r.factorization p + r.factorization p := by
      rw [Nat.factorization_mul hr_ne hr_ne, Finsupp.add_apply]
    have he_eq : e = r.factorization p + r.factorization p := by
      rw [← hlhs_fac, hr, hrhs_fac]
    refine ⟨⟨r.factorization p, he_eq⟩, ?_⟩
    let j := r.factorization p
    let s := r / p ^ j
    have hr_decomp : p ^ j * s = r := Nat.mul_div_cancel' (Nat.ordProj_dvd r p)
    have hmul_eq : p ^ e * k = p ^ e * (s * s) := by
      calc
        p ^ e * k = r * r := hr
        _ = (p ^ j * s) * (p ^ j * s) := by rw [hr_decomp]
        _ = (p ^ j * p ^ j) * (s * s) := by ring
        _ = p ^ e * (s * s) := by rw [← pow_add, ← he_eq]
    have hk_eq : k = s * s := Nat.mul_left_cancel (pow_pos hp.pos e) hmul_eq
    exact ⟨s, hk_eq⟩
  · rintro ⟨⟨j, rfl⟩, ⟨s, rfl⟩⟩
    refine ⟨p ^ j * s, ?_⟩
    rw [pow_add]
    ring

/-- Classical Liouville divisor-sum identity: `∑_{d ∣ n} λ(d) = 1_□(n)` for every `n : ℕ`. -/
theorem liouville_divisor_sum_eq_squareIndicator (n : ℕ) :
    (∑ d ∈ n.divisors, liouvilleParitySign d) = squareIndicatorInt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  rcases eq_or_ne n 0 with rfl | hn_ne
  · simp [squareIndicatorInt]
  rcases eq_or_ne n 1 with rfl | hn_ne_one
  · have hsq1 : IsSquare (1 : ℕ) := ⟨1, by ring⟩
    simp [squareIndicatorInt, hsq1, liouvilleParitySign_one]
  have hn_gt_one : 1 < n := by omega
  let p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hn_ne_one
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  let e := n.factorization p
  have hp_mem_pf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hn_ne⟩
  have he_ne_zero : e ≠ 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp_mem_pf
    exact hp_mem_pf
  have he_pos : 1 ≤ e := by omega
  have hdvd_pe : p ^ e ∣ n := Nat.ordProj_dvd n p
  let k := n / p ^ e
  have hpe_mul_k : p ^ e * k = n := Nat.mul_div_cancel' hdvd_pe
  have hk_not_dvd : ¬ (p ∣ k) := Nat.not_dvd_ordCompl hp hn_ne
  have hpe_gt_one : 1 < p ^ e := Nat.one_lt_pow he_ne_zero hp.one_lt
  have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_pe) (pow_pos hp.pos e)
  have hk_ne : k ≠ 0 := by omega
  have hk_lt : k < n := Nat.div_lt_self (by omega) hpe_gt_one
  have hdiv_sum :
      (∑ u ∈ n.divisors, liouvilleParitySign u) =
        (∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i) *
          (∑ d ∈ k.divisors, liouvilleParitySign d) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij'
      (fun id _ => p ^ id.1 * id.2)
      (fun u _ => (u.factorization p, u / p ^ (u.factorization p)))
      ?_ ?_ ?_ ?_ ?_
    · intro id hid
      rcases Finset.mem_product.mp hid with ⟨hi, hd⟩
      have hi_le : id.1 ≤ e := by
        rw [Finset.mem_range] at hi
        omega
      have hd_dvd : id.2 ∣ k := Nat.dvd_of_mem_divisors hd
      have hmul_dvd : p ^ id.1 * id.2 ∣ n := by
        rw [← hpe_mul_k]
        exact mul_dvd_mul (Nat.pow_dvd_pow p hi_le) hd_dvd
      exact Nat.mem_divisors.mpr ⟨hmul_dvd, hn_ne⟩
    · intro u hu
      have hu_dvd : u ∣ n := Nat.dvd_of_mem_divisors hu
      have hu_ne : u ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hu)
      have hfac_le : u.factorization p ≤ e :=
        ((Nat.factorization_le_iff_dvd hu_ne hn_ne).mpr hu_dvd) p
      have hi_mem : u.factorization p ∈ Finset.range (e + 1) := by
        rw [Finset.mem_range]
        omega
      let d := u / p ^ (u.factorization p)
      have hd_not_p : ¬ (p ∣ d) := Nat.not_dvd_ordCompl hp hu_ne
      have hcop_p_d : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hd_not_p
      have hcop_pe_d : Nat.Coprime (p ^ e) d := hcop_p_d.pow_left e
      have hd_dvd_u : d ∣ u := Nat.div_dvd_of_dvd (Nat.ordProj_dvd u p)
      have hd_dvd_pek : d ∣ p ^ e * k := by
        rw [hpe_mul_k]
        exact dvd_trans hd_dvd_u hu_dvd
      have hd_dvd_k : d ∣ k := hcop_pe_d.symm.dvd_of_dvd_mul_left hd_dvd_pek
      exact Finset.mem_product.mpr ⟨hi_mem, Nat.mem_divisors.mpr ⟨hd_dvd_k, hk_ne⟩⟩
    · intro id hid
      rcases Finset.mem_product.mp hid with ⟨_, hd⟩
      have hd_dvd : id.2 ∣ k := Nat.dvd_of_mem_divisors hd
      have hd_ne : id.2 ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
      have hd_not_p : ¬ (p ∣ id.2) := fun hpd => hk_not_dvd (dvd_trans hpd hd_dvd)
      have hd_fac : id.2.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd_not_p
      have hfac_eq : (p ^ id.1 * id.2).factorization p = id.1 := by
        rw [Nat.factorization_mul (pow_ne_zero id.1 hp.ne_zero) hd_ne, Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same, hd_fac, add_zero]
      rcases id with ⟨i, d⟩
      dsimp at hfac_eq ⊢
      ext
      · exact hfac_eq
      · rw [hfac_eq]
        exact Nat.mul_div_right d (pow_pos hp.pos i)
    · intro u _
      exact Nat.mul_div_cancel' (Nat.ordProj_dvd u p)
    · intro id hid
      rcases Finset.mem_product.mp hid with ⟨_, hd⟩
      have hd_ne : id.2 ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hd)
      have hpow_liouv : ∀ m : ℕ, liouvilleParitySign (p ^ m) = (-1 : ℤ) ^ m := by
        intro m
        induction m with
        | zero => simp [liouvilleParitySign_one]
        | succ m ihm =>
            rw [pow_succ, liouvilleParitySign_mul (pow_ne_zero m hp.ne_zero) hp.ne_zero,
              ihm, liouvilleParitySign_prime hp, pow_succ]
      rw [liouvilleParitySign_mul (pow_ne_zero id.1 hp.ne_zero) hd_ne, hpow_liouv id.1]
  rw [hdiv_sum, ih k hk_lt]
  have halt_sum :
      ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i) = if Even m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        by_cases hm_ev : Even m
        · have hpow : (-1 : ℤ) ^ (m + 1) = -1 := by
            rcases hm_ev with ⟨j, rfl⟩
            rw [pow_succ, ← two_mul, pow_mul]
            norm_num
          have hnot_ev1 : ¬ Even (m + 1) := by
            rcases hm_ev with ⟨j, rfl⟩
            rintro ⟨t, ht⟩
            omega
          simp [hm_ev, hnot_ev1, hpow]
        · have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_ev
          have hpow : (-1 : ℤ) ^ (m + 1) = 1 := by
            rcases hm_odd with ⟨j, rfl⟩
            have hrew : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
            rw [hrew, pow_mul]
            norm_num
          have hev1 : Even (m + 1) := by
            rcases hm_odd with ⟨j, rfl⟩
            exact ⟨j + 1, by omega⟩
          simp [hm_ev, hev1, hpow]
  rw [halt_sum e]
  unfold squareIndicatorInt
  have hsq_iff : IsSquare n ↔ Even e ∧ IsSquare k := by
    rw [← hpe_mul_k]
    exact isSquare_mul_prime_pow_iff hp hk_ne hk_not_dvd
  by_cases he_ev : Even e <;> by_cases hk_sq : IsSquare k <;>
    simp [hn_ne, hk_ne, hsq_iff, he_ev, hk_sq]

/-- `(λ * 1)(n) = 1_□(n)` as a Dirichlet convolution over `ℤ`. -/
theorem dirichletIntConvolution_liouville_posUnitInt_eq_squareIndicator (n : ℕ) :
    dirichletIntConvolution liouvilleParitySign posUnitInt n = squareIndicatorInt n := by
  by_cases hn : n = 0
  · subst hn
    simp [dirichletIntConvolution, squareIndicatorInt]
  rw [← liouville_divisor_sum_eq_squareIndicator n]
  unfold dirichletIntConvolution posUnitInt
  have hsum :
      (∑ uv ∈ Nat.divisorsAntidiagonal n,
        liouvilleParitySign uv.1 * (if uv.2 = 0 then 0 else 1)) =
        ∑ uv ∈ Nat.divisorsAntidiagonal n, liouvilleParitySign uv.1 := by
    refine Finset.sum_congr rfl fun uv huv => ?_
    have huv_eq : uv.1 * uv.2 = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
    have hsnd : uv.2 ≠ 0 := fun h0 => hn (by rw [← huv_eq, h0, mul_zero])
    simp [hsnd]
  rw [hsum, ← Nat.map_div_right_divisors, Finset.sum_map]
  rfl

/-- **Exact Twisted Divisor-Convolution Identity**:
`((λ · τ) * τ)(n) = (1_□ * 1_□)(n)` for every `n : ℕ`. -/
theorem twistedDivisor_convolution_eq_square_convolution (n : ℕ) :
    dirichletIntConvolution (fun u => liouvilleParitySign u * divisorCountInt u) divisorCountInt n =
      dirichletIntConvolution squareIndicatorInt squareIndicatorInt n := by
  have hlhs_fn :
      (fun u => liouvilleParitySign u * divisorCountInt u) =
        dirichletIntConvolution liouvilleParitySign liouvilleParitySign := by
    funext u
    exact (dirichletIntConvolution_liouville_self_eq_twistedDivisor u).symm
  have hrhs_fn :
      divisorCountInt = dirichletIntConvolution posUnitInt posUnitInt := by
    funext u
    exact (dirichletIntConvolution_posUnitInt_eq_divisorCountInt u).symm
  have hsq_fn :
      squareIndicatorInt = dirichletIntConvolution liouvilleParitySign posUnitInt := by
    funext u
    exact (dirichletIntConvolution_liouville_posUnitInt_eq_squareIndicator u).symm
  rw [hlhs_fn, hrhs_fn, hsq_fn]
  rw [dirichletIntConvolution_assoc liouvilleParitySign liouvilleParitySign
        (dirichletIntConvolution posUnitInt posUnitInt) n]
  have hmid :
      dirichletIntConvolution liouvilleParitySign
          (dirichletIntConvolution posUnitInt posUnitInt) =
        dirichletIntConvolution posUnitInt
          (dirichletIntConvolution liouvilleParitySign posUnitInt) := by
    have hcomm :
        dirichletIntConvolution liouvilleParitySign posUnitInt =
          dirichletIntConvolution posUnitInt liouvilleParitySign :=
      funext (dirichletIntConvolution_comm liouvilleParitySign posUnitInt)
    funext m
    conv_lhs =>
      rw [← dirichletIntConvolution_assoc liouvilleParitySign posUnitInt posUnitInt m,
        hcomm,
        dirichletIntConvolution_assoc posUnitInt liouvilleParitySign posUnitInt m]
  rw [hmid, ← dirichletIntConvolution_assoc liouvilleParitySign posUnitInt
        (dirichletIntConvolution liouvilleParitySign posUnitInt) n]

/-- Nonnegativity of the Liouville-twisted divisor convolution `((λ · τ) * τ)(n) ≥ 0` for all `n`. -/
theorem twistedDivisor_convolution_nonneg (n : ℕ) :
    0 ≤ dirichletIntConvolution
          (fun u => liouvilleParitySign u * divisorCountInt u) divisorCountInt n := by
  rw [twistedDivisor_convolution_eq_square_convolution]
  unfold dirichletIntConvolution squareIndicatorInt
  apply Finset.sum_nonneg
  intro uv _
  by_cases h1 : uv.1 ≠ 0 ∧ IsSquare uv.1 <;> by_cases h2 : uv.2 ≠ 0 ∧ IsSquare uv.2 <;>
    simp [h1, h2]

/-- Exact non-square annihilation: `((λ · τ) * τ)(n) = 0` for every non-square integer `n`. -/
theorem twistedDivisor_convolution_eq_zero_of_not_isSquare {n : ℕ}
    (hnsq : ¬ IsSquare n) :
    dirichletIntConvolution
      (fun u => liouvilleParitySign u * divisorCountInt u) divisorCountInt n = 0 := by
  rw [twistedDivisor_convolution_eq_square_convolution]
  unfold dirichletIntConvolution squareIndicatorInt
  apply Finset.sum_eq_zero
  intro uv huv
  have huv_eq : uv.1 * uv.2 = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
  by_cases h1 : uv.1 ≠ 0 ∧ IsSquare uv.1
  · by_cases h2 : uv.2 ≠ 0 ∧ IsSquare uv.2
    · exfalso
      apply hnsq
      rw [← huv_eq]
      exact h1.2.mul h2.2
    · simp [h1, h2]
  · simp [h1]

end TruthMines.GoldbachSpectralReflection
