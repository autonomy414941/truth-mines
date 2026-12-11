import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TruthMines.TwinPrimeSieveAndParityBarriers.ClementCongruenceAndAdmissibleTuples

/-!
# Twin-Shift Selberg Parity Involution Barriers and Spectral-Trace Off-Diagonal Obstructions

Establishes two fundamental method barriers for the Twin Prime Conjecture:

1. **Two-Dimensional Twin-Shift Selberg–Bombieri Parity Barrier**:
   On the joint divisibility configuration space `(Finset ι₁) × (Finset ι₂)` representing prime
   divisors of `n` and `n + 2` across arbitrary nonempty modulus pools `ι₁, ι₂`:
   - The nonnegative **parity-inverted mock distribution**
     `twinParityMockWeight S₁ S₂ = 1 - (-1)^(|S₁| + |S₂|) ∈ {0, 2}`
     vanishes identically on the twin-odd-parity sector `Odd |S₁| ∧ Odd |S₂|` (which contains every
     twin prime configuration `|S₁| = |S₂| = 1`), yet agrees identically with the uniform weight `1`
     and the twin-aligned weight `1 + (-1)^(|S₁| + |S₂|)` on **every** joint divisibility moment
     `T₁ ⊆ S₁ ∧ T₂ ⊆ S₂` with `T₁ ≠ univ ∨ T₂ ≠ univ` (in particular whenever
     `|T₁| + |T₂| < |ι₁| + |ι₂|`).
   - **Selberg Squared-Sieve Indistinguishability (`selberg_squared_sieve_twin_parity_indistinguishability`)**:
     every two-dimensional Selberg squared sieve `(∑_{A, B} ρ(A, B) 1_{A ⊆ S₁, B ⊆ S₂})^2` supported
     on `2 * (|A| + |B|) < |ι₁| + |ι₂|` evaluates to the exact same total weight on the twin-free
     mock distribution as on the uniform and twin-aligned distributions.
   - **Lower-Sieve Nonpositivity (`selberg_lower_sieve_nonpos_barrier`) & Upper-Sieve Factor-`2`
     Loss (`selberg_upper_sieve_factor_two_barrier`)**:
     any local-divisibility lower-bound sieve minorizing the twin-odd sector has total weight `≤ 0`,
     while any nonnegative local-divisibility upper-bound sieve majorizing the twin-odd sector has
     total weight at least `2` times the twin-odd sector cardinality.

2. **Spectral-Trace Off-Diagonal Blindness and Assumed-Limit Circularity (Zenodo 24833494 Barrier)**:
   - **Permutation-Isospectral Twin Blindness (`diagonal_spectrum_blind_to_twin_correlation`)**:
     for every scale `X = 4m` (`m ≥ 1`) and amplitude `w ≥ 0`, there exist permutation-conjugate
     nonnegative sequences `aPlus, aZero : ℕ → ℝ` (`aZero = aPlus ∘ modFourBlockEquiv`) sharing
     identical `diagonalMass` and `diagonalEnergy` at `X = 4m`, yet satisfying
     `shiftTwoCorrelation aPlus (4m) ≥ m * w^2` while `shiftTwoCorrelation aZero N = 0` for all `N`.
   - **Assumed Trace-Limit Circularity (`assumed_traceLimit_forces_twinPrimeConjecture`)**:
     assuming `shiftTwoCorrelation a X / X → c > 0` for any prime-supported sequence `a` directly
     forces `TwinPrimeConjecture`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.TwinPrimeSieveAndParityBarriers

open Finset

/-! ## Section 1: Exact Möbius / Liouville cancellation over supersets in a finite Boolean lattice -/

/-- Liouville parity sign `(-1) ^ |S|` of a divisor subset `S : Finset ι`. -/
def liouvilleSubsetSign {ι : Type*} (S : Finset ι) : ℝ :=
  (-1 : ℝ) ^ S.card

/-- Divisibility indicator `1` if `T ⊆ S`, else `0`. -/
def subsetDivIndicator {ι : Type*} [DecidableEq ι] (T S : Finset ι) : ℝ :=
  if T ⊆ S then 1 else 0

lemma subsetDivIndicator_mul {ι : Type*} [DecidableEq ι] (T₁ T₂ S : Finset ι) :
    subsetDivIndicator T₁ S * subsetDivIndicator T₂ S = subsetDivIndicator (T₁ ∪ T₂) S := by
  unfold subsetDivIndicator
  by_cases h1 : T₁ ⊆ S <;> by_cases h2 : T₂ ⊆ S
  · have hu : T₁ ∪ T₂ ⊆ S := union_subset h1 h2
    simp [h1, h2, hu]
  · have hu : ¬ (T₁ ∪ T₂ ⊆ S) := fun h => h2 (subset_union_right.trans h)
    simp [h1, h2, hu]
  · have hu : ¬ (T₁ ∪ T₂ ⊆ S) := fun h => h1 (subset_union_left.trans h)
    simp [h1, h2, hu]
  · have hu : ¬ (T₁ ∪ T₂ ⊆ S) := fun h => h1 (subset_union_left.trans h)
    simp [h1, h2, hu]

/-- **Exact Boolean Parity Cancellation**:
for every proper subset `T ≠ univ` of a finite type `ι`, the signed sum of `(-1)^|S|` over all
supersets `S ⊇ T` vanishes identically. -/
theorem sum_liouvilleSubsetSign_supersets_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ι} (hT : T ≠ univ) :
    (∑ S : Finset ι, liouvilleSubsetSign S * subsetDivIndicator T S) = 0 := by
  have hex : ∃ i₀ : ι, i₀ ∉ T := by
    by_contra hall
    push Not at hall
    apply hT
    ext i
    simp [hall i]
  obtain ⟨i₀, hi₀⟩ := hex
  let toggle : Finset ι → Finset ι := fun S =>
    if i₀ ∈ S then S.erase i₀ else insert i₀ S
  have htoggle_invol : ∀ S : Finset ι, toggle (toggle S) = S := by
    intro S
    dsimp [toggle]
    by_cases h : i₀ ∈ S
    · rw [ite_eq_left h]
      have hnot : i₀ ∉ S.erase i₀ := notMem_erase i₀ S
      rw [ite_eq_right hnot, insert_erase h]
    · rw [ite_eq_right h]
      have hmem : i₀ ∈ insert i₀ S := mem_insert_self i₀ S
      rw [ite_eq_left hmem, erase_insert h]
  have htoggle_ind : ∀ S : Finset ι,
      subsetDivIndicator T (toggle S) = subsetDivIndicator T S := by
    intro S
    by_cases h : i₀ ∈ S
    · have htg : toggle S = S.erase i₀ := ite_eq_left h
      rw [htg]
      unfold subsetDivIndicator
      have hiff : T ⊆ S.erase i₀ ↔ T ⊆ S := by
        constructor
        · exact fun hsub => hsub.trans (erase_subset i₀ S)
        · intro hsub x hx
          exact mem_erase.mpr ⟨fun hxi => hi₀ (hxi ▸ hx), hsub hx⟩
      by_cases hsub : T ⊆ S
      · simp [hiff.mpr hsub, hsub]
      · have hnsub : ¬ (T ⊆ S.erase i₀) := fun hs => hsub (hiff.mp hs)
        simp [hnsub, hsub]
    · have htg : toggle S = insert i₀ S := ite_eq_right h
      rw [htg]
      unfold subsetDivIndicator
      have hiff : T ⊆ insert i₀ S ↔ T ⊆ S := by
        constructor
        · intro hsub x hx
          rcases mem_insert.mp (hsub hx) with hxi | hxS
          · exact (hi₀ (hxi ▸ hx)).elim
          · exact hxS
        · exact fun hsub => hsub.trans (subset_insert i₀ S)
      by_cases hsub : T ⊆ S
      · simp [hiff.mpr hsub, hsub]
      · have hnsub : ¬ (T ⊆ insert i₀ S) := fun hs => hsub (hiff.mp hs)
        simp [hnsub, hsub]
  have htoggle_sign : ∀ S : Finset ι,
      liouvilleSubsetSign (toggle S) = -liouvilleSubsetSign S := by
    intro S
    unfold liouvilleSubsetSign
    dsimp [toggle]
    by_cases h : i₀ ∈ S
    · rw [ite_eq_left h]
      have hcard : S.card = (S.erase i₀).card + 1 := (card_erase_add_one h).symm
      rw [hcard, pow_succ]
      ring
    · rw [ite_eq_right h, card_insert_of_notMem h, pow_succ]
      ring
  let f : Finset ι → ℝ := fun S => liouvilleSubsetSign S * subsetDivIndicator T S
  have hbij : (∑ S : Finset ι, f S) = ∑ S : Finset ι, f (toggle S) := by
    symm
    exact Fintype.sum_bijective toggle
      ⟨fun a b hab => by
        have := congrArg toggle hab
        rwa [htoggle_invol, htoggle_invol] at this,
       fun b => ⟨toggle b, htoggle_invol b⟩⟩
      (fun S => f (toggle S)) f (fun _ => rfl)
  have hneg : (∑ S : Finset ι, f (toggle S)) = -∑ S : Finset ι, f S := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun S _ => ?_
    dsimp [f]
    rw [htoggle_sign, htoggle_ind]
    ring
  linarith

/-! ## Section 2: Two-dimensional twin-shift parity-inverted distribution and Selberg barriers -/

/-- Joint parity-inverted mock distribution `1 - (-1)^(|S₁| + |S₂|) ∈ {0, 2}` on
`Finset ι₁ × Finset ι₂`. -/
def twinParityMockWeight {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂) : ℝ :=
  1 - liouvilleSubsetSign S₁ * liouvilleSubsetSign S₂

/-- Joint twin-aligned distribution `1 + (-1)^(|S₁| + |S₂|) ∈ {0, 2}` on
`Finset ι₁ × Finset ι₂`. -/
def twinParityAlignedWeight {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂) : ℝ :=
  1 + liouvilleSubsetSign S₁ * liouvilleSubsetSign S₂

/-- The twin-odd-parity sector `{(S₁, S₂) | Odd |S₁| ∧ Odd |S₂|}` containing all twin-prime
configurations (`|S₁| = 1 ∧ |S₂| = 1`). -/
def IsTwinOddParity {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂) : Prop :=
  Odd S₁.card ∧ Odd S₂.card

lemma twinParityMockWeight_nonneg {ι₁ ι₂ : Type*} (S₁ : Finset ι₁) (S₂ : Finset ι₂) :
    0 ≤ twinParityMockWeight S₁ S₂ := by
  unfold twinParityMockWeight liouvilleSubsetSign
  rw [← pow_add]
  rcases Nat.even_or_odd (S₁.card + S₂.card) with hev | hodd
  · rw [hev.neg_one_pow]
    norm_num
  · rw [hodd.neg_one_pow]
    norm_num

/-- `twinParityMockWeight` vanishes identically on the entire twin-odd-parity sector. -/
theorem twinParityMockWeight_eq_zero_of_twinOdd {ι₁ ι₂ : Type*}
    {S₁ : Finset ι₁} {S₂ : Finset ι₂} (hodd : IsTwinOddParity S₁ S₂) :
    twinParityMockWeight S₁ S₂ = 0 := by
  unfold twinParityMockWeight liouvilleSubsetSign
  rw [hodd.1.neg_one_pow, hodd.2.neg_one_pow]
  norm_num

/-- `twinParityAlignedWeight` equals `2` on the entire twin-odd-parity sector. -/
theorem twinParityAlignedWeight_eq_two_of_twinOdd {ι₁ ι₂ : Type*}
    {S₁ : Finset ι₁} {S₂ : Finset ι₂} (hodd : IsTwinOddParity S₁ S₂) :
    twinParityAlignedWeight S₁ S₂ = 2 := by
  unfold twinParityAlignedWeight liouvilleSubsetSign
  rw [hodd.1.neg_one_pow, hodd.2.neg_one_pow]
  norm_num

/-- **Joint Divisibility Moment Indistinguishability**:
whenever `T₁ ≠ univ ∨ T₂ ≠ univ`, the joint divisibility correlation takes the exact same value
for `twinParityMockWeight`, `1`, and `twinParityAlignedWeight`. -/
theorem twinParity_joint_moment_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {T₁ : Finset ι₁} {T₂ : Finset ι₂}
    (hproper : T₁ ≠ univ ∨ T₂ ≠ univ) :
    (∑ p : Finset ι₁ × Finset ι₂,
        twinParityMockWeight p.1 p.2 *
          (subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2)) =
      (∑ p : Finset ι₁ × Finset ι₂,
          subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2) ∧
    (∑ p : Finset ι₁ × Finset ι₂,
        twinParityAlignedWeight p.1 p.2 *
          (subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2)) =
      (∑ p : Finset ι₁ × Finset ι₂,
          subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2) := by
  have hcross_zero :
      (∑ p : Finset ι₁ × Finset ι₂,
          (liouvilleSubsetSign p.1 * liouvilleSubsetSign p.2) *
            (subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2)) = 0 := by
    have hfact :
        (∑ p : Finset ι₁ × Finset ι₂,
            (liouvilleSubsetSign p.1 * liouvilleSubsetSign p.2) *
              (subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2)) =
          (∑ S₁ : Finset ι₁, liouvilleSubsetSign S₁ * subsetDivIndicator T₁ S₁) *
            (∑ S₂ : Finset ι₂, liouvilleSubsetSign S₂ * subsetDivIndicator T₂ S₂) := by
      rw [Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun S₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun S₂ _ => ?_
      ring
    rw [hfact]
    rcases hproper with h1 | h2
    · rw [sum_liouvilleSubsetSign_supersets_eq_zero h1, zero_mul]
    · rw [sum_liouvilleSubsetSign_supersets_eq_zero h2, mul_zero]
  constructor
  · have hsub :
        (∑ p : Finset ι₁ × Finset ι₂,
            twinParityMockWeight p.1 p.2 *
              (subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2)) =
          (∑ p : Finset ι₁ × Finset ι₂,
              subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2) -
            (∑ p : Finset ι₁ × Finset ι₂,
                (liouvilleSubsetSign p.1 * liouvilleSubsetSign p.2) *
                  (subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      unfold twinParityMockWeight
      ring
    rw [hsub, hcross_zero, sub_zero]
  · have hadd :
        (∑ p : Finset ι₁ × Finset ι₂,
            twinParityAlignedWeight p.1 p.2 *
              (subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2)) =
          (∑ p : Finset ι₁ × Finset ι₂,
              subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2) +
            (∑ p : Finset ι₁ × Finset ι₂,
                (liouvilleSubsetSign p.1 * liouvilleSubsetSign p.2) *
                  (subsetDivIndicator T₁ p.1 * subsetDivIndicator T₂ p.2)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      unfold twinParityAlignedWeight
      ring
    rw [hadd, hcross_zero, add_zero]

/-- Two-dimensional local-divisibility sieve polynomial. -/
def jointSieveEval {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (c : Finset ι₁ × Finset ι₂ → ℝ) (S₁ : Finset ι₁) (S₂ : Finset ι₂) : ℝ :=
  ∑ q : Finset ι₁ × Finset ι₂,
    c q * (subsetDivIndicator q.1 S₁ * subsetDivIndicator q.2 S₂)

/-- Master expectation invariance for any bounded-level joint sieve `c` supported on
`|A| + |B| < |ι₁| + |ι₂|`. -/
theorem jointSieveEval_expectation_invariance {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (c : Finset ι₁ × Finset ι₂ → ℝ)
    (hsupp : ∀ q : Finset ι₁ × Finset ι₂,
      c q ≠ 0 → q.1.card + q.2.card < Fintype.card ι₁ + Fintype.card ι₂) :
    (∑ p : Finset ι₁ × Finset ι₂, twinParityMockWeight p.1 p.2 * jointSieveEval c p.1 p.2) =
      (∑ p : Finset ι₁ × Finset ι₂, jointSieveEval c p.1 p.2) ∧
    (∑ p : Finset ι₁ × Finset ι₂, twinParityAlignedWeight p.1 p.2 * jointSieveEval c p.1 p.2) =
      (∑ p : Finset ι₁ × Finset ι₂, jointSieveEval c p.1 p.2) := by
  have hterm : ∀ q : Finset ι₁ × Finset ι₂,
      (∑ p : Finset ι₁ × Finset ι₂,
          twinParityMockWeight p.1 p.2 *
            (c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2))) =
        (∑ p : Finset ι₁ × Finset ι₂,
            c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2)) ∧
      (∑ p : Finset ι₁ × Finset ι₂,
          twinParityAlignedWeight p.1 p.2 *
            (c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2))) =
        (∑ p : Finset ι₁ × Finset ι₂,
            c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2)) := by
    intro q
    by_cases hcq : c q = 0
    · simp [hcq]
    · have hlt := hsupp q hcq
      have hproper : q.1 ≠ univ ∨ q.2 ≠ univ := by
        by_contra hboth
        push Not at hboth
        rw [hboth.1, hboth.2, card_univ, card_univ] at hlt
        omega
      obtain ⟨hm, ha⟩ := twinParity_joint_moment_eq hproper
      constructor
      · calc (∑ p : Finset ι₁ × Finset ι₂,
                twinParityMockWeight p.1 p.2 *
                  (c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2)))
            = c q * ∑ p : Finset ι₁ × Finset ι₂,
                twinParityMockWeight p.1 p.2 *
                  (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2) := by
              rw [mul_sum]
              refine sum_congr rfl fun p _ => by ring
          _ = c q * ∑ p : Finset ι₁ × Finset ι₂,
                subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2 := by rw [hm]
          _ = ∑ p : Finset ι₁ × Finset ι₂,
                c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2) := by
              rw [mul_sum]
      · calc (∑ p : Finset ι₁ × Finset ι₂,
                twinParityAlignedWeight p.1 p.2 *
                  (c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2)))
            = c q * ∑ p : Finset ι₁ × Finset ι₂,
                twinParityAlignedWeight p.1 p.2 *
                  (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2) := by
              rw [mul_sum]
              refine sum_congr rfl fun p _ => by ring
          _ = c q * ∑ p : Finset ι₁ × Finset ι₂,
                subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2 := by rw [ha]
          _ = ∑ p : Finset ι₁ × Finset ι₂,
                c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2) := by
              rw [mul_sum]
  constructor
  · calc (∑ p : Finset ι₁ × Finset ι₂, twinParityMockWeight p.1 p.2 * jointSieveEval c p.1 p.2)
        = ∑ q : Finset ι₁ × Finset ι₂, ∑ p : Finset ι₁ × Finset ι₂,
            twinParityMockWeight p.1 p.2 *
              (c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2)) := by
          unfold jointSieveEval
          simp_rw [mul_sum]
          exact sum_comm
      _ = ∑ q : Finset ι₁ × Finset ι₂, ∑ p : Finset ι₁ × Finset ι₂,
            c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2) :=
          sum_congr rfl fun q _ => (hterm q).1
      _ = ∑ p : Finset ι₁ × Finset ι₂, jointSieveEval c p.1 p.2 := by
          unfold jointSieveEval
          exact sum_comm
  · calc (∑ p : Finset ι₁ × Finset ι₂, twinParityAlignedWeight p.1 p.2 * jointSieveEval c p.1 p.2)
        = ∑ q : Finset ι₁ × Finset ι₂, ∑ p : Finset ι₁ × Finset ι₂,
            twinParityAlignedWeight p.1 p.2 *
              (c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2)) := by
          unfold jointSieveEval
          simp_rw [mul_sum]
          exact sum_comm
      _ = ∑ q : Finset ι₁ × Finset ι₂, ∑ p : Finset ι₁ × Finset ι₂,
            c q * (subsetDivIndicator q.1 p.1 * subsetDivIndicator q.2 p.2) :=
          sum_congr rfl fun q _ => (hterm q).2
      _ = ∑ p : Finset ι₁ × Finset ι₂, jointSieveEval c p.1 p.2 := by
          unfold jointSieveEval
          exact sum_comm

/-- **Selberg Squared-Sieve Twin-Parity Indistinguishability Theorem**:
for any two-dimensional Selberg amplitude `ρ : Finset ι₁ × Finset ι₂ → ℝ` supported on
`2 * (|A| + |B|) < |ι₁| + |ι₂|`, `(jointSieveEval ρ S₁ S₂)^2` has identical total sums against
`twinParityMockWeight`, `1`, and `twinParityAlignedWeight`. -/
theorem selberg_squared_sieve_twin_parity_indistinguishability {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (ρ : Finset ι₁ × Finset ι₂ → ℝ)
    (hρ : ∀ q : Finset ι₁ × Finset ι₂,
      ρ q ≠ 0 → 2 * (q.1.card + q.2.card) < Fintype.card ι₁ + Fintype.card ι₂) :
    (∑ p : Finset ι₁ × Finset ι₂,
        twinParityMockWeight p.1 p.2 * (jointSieveEval ρ p.1 p.2) ^ 2) =
      (∑ p : Finset ι₁ × Finset ι₂, (jointSieveEval ρ p.1 p.2) ^ 2) ∧
    (∑ p : Finset ι₁ × Finset ι₂,
        twinParityAlignedWeight p.1 p.2 * (jointSieveEval ρ p.1 p.2) ^ 2) =
      (∑ p : Finset ι₁ × Finset ι₂, (jointSieveEval ρ p.1 p.2) ^ 2) := by
  have hpair : ∀ q₁ q₂ : Finset ι₁ × Finset ι₂,
      (∑ p : Finset ι₁ × Finset ι₂,
          twinParityMockWeight p.1 p.2 *
            ((ρ q₁ * ρ q₂) *
              (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 * subsetDivIndicator (q₁.2 ∪ q₂.2) p.2))) =
        (∑ p : Finset ι₁ × Finset ι₂,
            (ρ q₁ * ρ q₂) *
              (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 * subsetDivIndicator (q₁.2 ∪ q₂.2) p.2)) ∧
      (∑ p : Finset ι₁ × Finset ι₂,
          twinParityAlignedWeight p.1 p.2 *
            ((ρ q₁ * ρ q₂) *
              (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 * subsetDivIndicator (q₁.2 ∪ q₂.2) p.2))) =
        (∑ p : Finset ι₁ × Finset ι₂,
            (ρ q₁ * ρ q₂) *
              (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 * subsetDivIndicator (q₁.2 ∪ q₂.2) p.2)) := by
    intro q₁ q₂
    by_cases h1 : ρ q₁ = 0
    · simp [h1]
    · by_cases h2 : ρ q₂ = 0
      · simp [h2]
      · have hb1 := hρ q₁ h1
        have hb2 := hρ q₂ h2
        have hcard_u1 : (q₁.1 ∪ q₂.1).card ≤ q₁.1.card + q₂.1.card := card_union_le _ _
        have hcard_u2 : (q₁.2 ∪ q₂.2).card ≤ q₁.2.card + q₂.2.card := card_union_le _ _
        have hlt :
            (q₁.1 ∪ q₂.1).card + (q₁.2 ∪ q₂.2).card < Fintype.card ι₁ + Fintype.card ι₂ := by
          omega
        have hproper : (q₁.1 ∪ q₂.1) ≠ univ ∨ (q₁.2 ∪ q₂.2) ≠ univ := by
          by_contra hboth
          push Not at hboth
          rw [hboth.1, hboth.2, card_univ, card_univ] at hlt
          omega
        obtain ⟨hm, ha⟩ := twinParity_joint_moment_eq hproper
        constructor
        · calc (∑ p : Finset ι₁ × Finset ι₂,
                  twinParityMockWeight p.1 p.2 *
                    ((ρ q₁ * ρ q₂) *
                      (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                        subsetDivIndicator (q₁.2 ∪ q₂.2) p.2)))
              = (ρ q₁ * ρ q₂) * ∑ p : Finset ι₁ × Finset ι₂,
                  twinParityMockWeight p.1 p.2 *
                    (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                      subsetDivIndicator (q₁.2 ∪ q₂.2) p.2) := by
                rw [mul_sum]
                refine sum_congr rfl fun p _ => by ring
            _ = (ρ q₁ * ρ q₂) * ∑ p : Finset ι₁ × Finset ι₂,
                  subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                    subsetDivIndicator (q₁.2 ∪ q₂.2) p.2 := by rw [hm]
            _ = ∑ p : Finset ι₁ × Finset ι₂,
                  (ρ q₁ * ρ q₂) *
                    (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                      subsetDivIndicator (q₁.2 ∪ q₂.2) p.2) := by rw [mul_sum]
        · calc (∑ p : Finset ι₁ × Finset ι₂,
                  twinParityAlignedWeight p.1 p.2 *
                    ((ρ q₁ * ρ q₂) *
                      (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                        subsetDivIndicator (q₁.2 ∪ q₂.2) p.2)))
              = (ρ q₁ * ρ q₂) * ∑ p : Finset ι₁ × Finset ι₂,
                  twinParityAlignedWeight p.1 p.2 *
                    (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                      subsetDivIndicator (q₁.2 ∪ q₂.2) p.2) := by
                rw [mul_sum]
                refine sum_congr rfl fun p _ => by ring
            _ = (ρ q₁ * ρ q₂) * ∑ p : Finset ι₁ × Finset ι₂,
                  subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                    subsetDivIndicator (q₁.2 ∪ q₂.2) p.2 := by rw [ha]
            _ = ∑ p : Finset ι₁ × Finset ι₂,
                  (ρ q₁ * ρ q₂) *
                    (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                      subsetDivIndicator (q₁.2 ∪ q₂.2) p.2) := by rw [mul_sum]
  have hsq_expand : ∀ S₁ S₂,
      (jointSieveEval ρ S₁ S₂) ^ 2 =
        ∑ q₁ : Finset ι₁ × Finset ι₂, ∑ q₂ : Finset ι₁ × Finset ι₂,
          (ρ q₁ * ρ q₂) *
            (subsetDivIndicator (q₁.1 ∪ q₂.1) S₁ * subsetDivIndicator (q₁.2 ∪ q₂.2) S₂) := by
    intro S₁ S₂
    rw [sq, jointSieveEval, sum_mul]
    refine sum_congr rfl fun q₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q₂ _ => ?_
    rw [← subsetDivIndicator_mul, ← subsetDivIndicator_mul]
    ring
  constructor
  · simp_rw [hsq_expand, mul_sum]
    rw [sum_comm]
    calc (∑ q₁ : Finset ι₁ × Finset ι₂, ∑ p : Finset ι₁ × Finset ι₂,
            ∑ q₂ : Finset ι₁ × Finset ι₂,
              twinParityMockWeight p.1 p.2 *
                ((ρ q₁ * ρ q₂) *
                  (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                    subsetDivIndicator (q₁.2 ∪ q₂.2) p.2)))
        = ∑ q₁ : Finset ι₁ × Finset ι₂, ∑ q₂ : Finset ι₁ × Finset ι₂,
            ∑ p : Finset ι₁ × Finset ι₂,
              twinParityMockWeight p.1 p.2 *
                ((ρ q₁ * ρ q₂) *
                  (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                    subsetDivIndicator (q₁.2 ∪ q₂.2) p.2)) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ q₁ : Finset ι₁ × Finset ι₂, ∑ q₂ : Finset ι₁ × Finset ι₂,
            ∑ p : Finset ι₁ × Finset ι₂,
              (ρ q₁ * ρ q₂) *
                (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                  subsetDivIndicator (q₁.2 ∪ q₂.2) p.2) :=
          sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => (hpair q₁ q₂).1
      _ = ∑ q₁ : Finset ι₁ × Finset ι₂, ∑ p : Finset ι₁ × Finset ι₂,
            ∑ q₂ : Finset ι₁ × Finset ι₂,
              (ρ q₁ * ρ q₂) *
                (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                  subsetDivIndicator (q₁.2 ∪ q₂.2) p.2) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  · simp_rw [hsq_expand, mul_sum]
    rw [sum_comm]
    calc (∑ q₁ : Finset ι₁ × Finset ι₂, ∑ p : Finset ι₁ × Finset ι₂,
            ∑ q₂ : Finset ι₁ × Finset ι₂,
              twinParityAlignedWeight p.1 p.2 *
                ((ρ q₁ * ρ q₂) *
                  (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                    subsetDivIndicator (q₁.2 ∪ q₂.2) p.2)))
        = ∑ q₁ : Finset ι₁ × Finset ι₂, ∑ q₂ : Finset ι₁ × Finset ι₂,
            ∑ p : Finset ι₁ × Finset ι₂,
              twinParityAlignedWeight p.1 p.2 *
                ((ρ q₁ * ρ q₂) *
                  (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                    subsetDivIndicator (q₁.2 ∪ q₂.2) p.2)) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ q₁ : Finset ι₁ × Finset ι₂, ∑ q₂ : Finset ι₁ × Finset ι₂,
            ∑ p : Finset ι₁ × Finset ι₂,
              (ρ q₁ * ρ q₂) *
                (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                  subsetDivIndicator (q₁.2 ∪ q₂.2) p.2) :=
          sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => (hpair q₁ q₂).2
      _ = ∑ q₁ : Finset ι₁ × Finset ι₂, ∑ p : Finset ι₁ × Finset ι₂,
            ∑ q₂ : Finset ι₁ × Finset ι₂,
              (ρ q₁ * ρ q₂) *
                (subsetDivIndicator (q₁.1 ∪ q₂.1) p.1 *
                  subsetDivIndicator (q₁.2 ∪ q₂.2) p.2) :=
          sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm

/-- **Lower-Sieve Nonpositivity Barrier**. -/
theorem selberg_lower_sieve_nonpos_barrier {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (c : Finset ι₁ × Finset ι₂ → ℝ)
    (hsupp : ∀ q : Finset ι₁ × Finset ι₂,
      c q ≠ 0 → q.1.card + q.2.card < Fintype.card ι₁ + Fintype.card ι₂)
    (hminor : ∀ S₁ S₂,
      jointSieveEval c S₁ S₂ ≤ if Odd S₁.card ∧ Odd S₂.card then (1 : ℝ) else 0) :
    (∑ p : Finset ι₁ × Finset ι₂, jointSieveEval c p.1 p.2) ≤ 0 := by
  rw [← (jointSieveEval_expectation_invariance c hsupp).1]
  refine sum_nonpos fun p _ => ?_
  by_cases hodd : Odd p.1.card ∧ Odd p.2.card
  · rw [twinParityMockWeight_eq_zero_of_twinOdd hodd, zero_mul]
  · have hle0 : jointSieveEval c p.1 p.2 ≤ 0 := by
      have hm := hminor p.1 p.2
      rwa [ite_eq_right hodd] at hm
    exact mul_nonpos_of_nonneg_of_nonpos (twinParityMockWeight_nonneg p.1 p.2) hle0

/-- **Upper-Sieve Factor-`2` Parity Loss Barrier**. -/
theorem selberg_upper_sieve_factor_two_barrier {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (c : Finset ι₁ × Finset ι₂ → ℝ)
    (hsupp : ∀ q : Finset ι₁ × Finset ι₂,
      c q ≠ 0 → q.1.card + q.2.card < Fintype.card ι₁ + Fintype.card ι₂)
    (hnonneg : ∀ S₁ S₂, 0 ≤ jointSieveEval c S₁ S₂)
    (hmajor : ∀ S₁ S₂, Odd S₁.card ∧ Odd S₂.card → 1 ≤ jointSieveEval c S₁ S₂) :
    2 * ((univ.filter fun p : Finset ι₁ × Finset ι₂ => Odd p.1.card ∧ Odd p.2.card).card : ℝ) ≤
      ∑ p : Finset ι₁ × Finset ι₂, jointSieveEval c p.1 p.2 := by
  rw [← (jointSieveEval_expectation_invariance c hsupp).2]
  have hterm_ge : ∀ p : Finset ι₁ × Finset ι₂,
      (if Odd p.1.card ∧ Odd p.2.card then (2 : ℝ) else 0) ≤
        twinParityAlignedWeight p.1 p.2 * jointSieveEval c p.1 p.2 := by
    intro p
    by_cases hodd : Odd p.1.card ∧ Odd p.2.card
    · rw [ite_eq_left hodd, twinParityAlignedWeight_eq_two_of_twinOdd hodd]
      have h1 := hmajor p.1 p.2 hodd
      linarith
    · rw [ite_eq_right hodd]
      have ha_nonneg : 0 ≤ twinParityAlignedWeight p.1 p.2 := by
        unfold twinParityAlignedWeight liouvilleSubsetSign
        rw [← pow_add]
        rcases Nat.even_or_odd (p.1.card + p.2.card) with hev | hod
        · rw [hev.neg_one_pow]; norm_num
        · rw [hod.neg_one_pow]; norm_num
      exact mul_nonneg ha_nonneg (hnonneg p.1 p.2)
  calc 2 * ((univ.filter fun p : Finset ι₁ × Finset ι₂ => Odd p.1.card ∧ Odd p.2.card).card : ℝ)
      = ∑ p : Finset ι₁ × Finset ι₂, (if Odd p.1.card ∧ Odd p.2.card then (2 : ℝ) else 0) := by
          rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ p : Finset ι₁ × Finset ι₂,
          twinParityAlignedWeight p.1 p.2 * jointSieveEval c p.1 p.2 :=
        sum_le_sum fun p _ => hterm_ge p

/-! ## Section 3: Spectral-trace off-diagonal blindness and assumed-limit circularity -/

/-- Shift-`2` correlation sum `∑_{n < X} a(n) * a(n + 2)`. -/
def shiftTwoCorrelation (a : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range X, a n * a (n + 2)

/-- Diagonal `ℓ¹` mass `∑_{n < X} a(n)`. -/
def diagonalMass (a : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range X, a n

/-- Diagonal `ℓ²` trace `∑_{n < X} a(n)^2`. -/
def diagonalEnergy (a : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range X, a n ^ 2

/-- Block involution on `ℕ` swapping `4j + 1 ↔ 4j + 2` within every length-`4` block `[4j, 4j + 3]`
and fixing `4j` and `4j + 3`. -/
def modFourBlockSwap (n : ℕ) : ℕ :=
  if n % 4 = 1 then n + 1 else if n % 4 = 2 then n - 1 else n

lemma modFourBlockSwap_involutive : Function.Involutive modFourBlockSwap := by
  intro n
  unfold modFourBlockSwap
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · simp [h0]
  · have h1' : (n + 1) % 4 = 2 := by omega
    simp [h1, h1']
  · have hn_ge1 : 1 ≤ n := by omega
    have h2' : (n - 1) % 4 = 1 := by omega
    simp [h2, h2']
    omega
  · have h3a : n % 4 ≠ 1 := by omega
    have h3b : n % 4 ≠ 2 := by omega
    simp [h3a, h3b]

lemma modFourBlockSwap_lt_four_mul {m n : ℕ} (hn : n < 4 * m) :
    modFourBlockSwap n < 4 * m := by
  unfold modFourBlockSwap
  split_ifs <;> omega

/-- Equivariant bijection `ℕ ≃ ℕ` induced by `modFourBlockSwap`. -/
def modFourBlockEquiv : ℕ ≃ ℕ :=
  modFourBlockSwap_involutive.toPerm modFourBlockSwap

/-- **Permutation-Isospectral Twin-Correlation Blindness**. -/
theorem diagonal_spectrum_blind_to_twin_correlation (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∃ aPlus aZero : ℕ → ℝ,
      (∀ n, 0 ≤ aPlus n) ∧
      (∀ n, aZero n = aPlus (modFourBlockEquiv n)) ∧
      diagonalMass aZero (4 * m) = diagonalMass aPlus (4 * m) ∧
      diagonalEnergy aZero (4 * m) = diagonalEnergy aPlus (4 * m) ∧
      (m : ℝ) * w ^ 2 ≤ shiftTwoCorrelation aPlus (4 * m) ∧
      (∀ N : ℕ, shiftTwoCorrelation aZero N = 0) := by
  let aPlus : ℕ → ℝ := fun n =>
    if n < 4 * m ∧ (n % 4 = 0 ∨ n % 4 = 2) then w else 0
  let aZero : ℕ → ℝ := fun n => aPlus (modFourBlockEquiv n)
  have haPlus_nonneg : ∀ n, 0 ≤ aPlus n := by
    intro n
    dsimp [aPlus]
    split_ifs <;> linarith
  have hbij_range : ∀ g : ℕ → ℝ,
      (∑ n ∈ Finset.range (4 * m), g (modFourBlockEquiv n)) =
        ∑ n ∈ Finset.range (4 * m), g n := by
    intro g
    refine Finset.sum_bijective modFourBlockEquiv
      modFourBlockEquiv.bijective
      (fun n => by
        simp only [Finset.mem_range, modFourBlockEquiv, Function.Involutive.coe_toPerm]
        constructor
        · exact modFourBlockSwap_lt_four_mul
        · intro hlt
          have hinv := modFourBlockSwap_involutive n
          rw [← hinv]
          exact modFourBlockSwap_lt_four_mul hlt)
      (fun _ _ => rfl)
  have hmass : diagonalMass aZero (4 * m) = diagonalMass aPlus (4 * m) :=
    hbij_range aPlus
  have henergy : diagonalEnergy aZero (4 * m) = diagonalEnergy aPlus (4 * m) :=
    hbij_range (fun n => aPlus n ^ 2)
  have hplus_corr : (m : ℝ) * w ^ 2 ≤ shiftTwoCorrelation aPlus (4 * m) := by
    unfold shiftTwoCorrelation
    let inj : ℕ ↪ ℕ := ⟨fun j => 4 * j, fun j₁ j₂ h => by dsimp at h; omega⟩
    have hsub : (Finset.range m).map inj ⊆ Finset.range (4 * m) := by
      intro n hn
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hn
      rw [Finset.mem_range] at hj ⊢
      change 4 * j < 4 * m
      omega
    calc (m : ℝ) * w ^ 2
        = ∑ j ∈ Finset.range m, w ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range m, aPlus (4 * j) * aPlus (4 * j + 2) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            have h1 : 4 * j < 4 * m ∧ ((4 * j) % 4 = 0 ∨ (4 * j) % 4 = 2) :=
              ⟨by omega, Or.inl (by omega)⟩
            have h2 : 4 * j + 2 < 4 * m ∧ ((4 * j + 2) % 4 = 0 ∨ (4 * j + 2) % 4 = 2) :=
              ⟨by omega, Or.inr (by omega)⟩
            dsimp [aPlus]
            rw [ite_eq_left h1, ite_eq_left h2, sq]
      _ = ∑ n ∈ (Finset.range m).map inj, aPlus n * aPlus (n + 2) :=
            (Finset.sum_map (Finset.range m) inj (fun n => aPlus n * aPlus (n + 2))).symm
      _ ≤ ∑ n ∈ Finset.range (4 * m), aPlus n * aPlus (n + 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun n _ _ => mul_nonneg (haPlus_nonneg n) (haPlus_nonneg (n + 2)))
  have hzero_corr : ∀ N : ℕ, shiftTwoCorrelation aZero N = 0 := by
    intro N
    unfold shiftTwoCorrelation
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hmod01 : n % 4 = 0 ∨ n % 4 = 1
    · have hswap2_odd :
          modFourBlockSwap (n + 2) % 4 = 1 ∨ modFourBlockSwap (n + 2) % 4 = 3 := by
        unfold modFourBlockSwap
        split_ifs <;> omega
      have ha2 : aZero (n + 2) = 0 := by
        dsimp [aZero, aPlus, modFourBlockEquiv]
        refine ite_eq_right ?_
        rintro ⟨_, h02⟩
        rcases hswap2_odd with ho1 | ho3 <;> rcases h02 with he0 | he2 <;> omega
      rw [ha2, mul_zero]
    · have hswap_odd :
          modFourBlockSwap n % 4 = 1 ∨ modFourBlockSwap n % 4 = 3 := by
        unfold modFourBlockSwap
        split_ifs <;> omega
      have ha1 : aZero n = 0 := by
        dsimp [aZero, aPlus, modFourBlockEquiv]
        refine ite_eq_right ?_
        rintro ⟨_, h02⟩
        rcases hswap_odd with ho1 | ho3 <;> rcases h02 with he0 | he2 <;> omega
      rw [ha1, zero_mul]
  exact ⟨aPlus, aZero, haPlus_nonneg, fun _ => rfl, hmass, henergy, hplus_corr, hzero_corr⟩

/-- **Assumed Trace-Limit Circularity Theorem (Zenodo 24833494 Obstruction)**. -/
theorem infinite_shiftTwo_support_of_tendsto_pos {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (htend : Filter.Tendsto (fun X : ℕ => shiftTwoCorrelation a X / (X : ℝ))
      Filter.atTop (nhds c)) :
    {n : ℕ | a n ≠ 0 ∧ a (n + 2) ≠ 0}.Infinite := by
  intro hfin
  let S : Finset ℕ := hfin.toFinset
  let N₀ : ℕ := S.sup id + 1
  have hzero_ge : ∀ n ≥ N₀, a n * a (n + 2) = 0 := by
    intro n hn
    by_contra hprod
    have hmem : n ∈ S :=
      (Set.Finite.mem_toFinset hfin).mpr ⟨left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩
    have hle : n ≤ S.sup id := Finset.le_sup (f := id) hmem
    dsimp [N₀] at hn
    omega
  have hconst : ∀ X ≥ N₀, shiftTwoCorrelation a X = shiftTwoCorrelation a N₀ := by
    intro X hX
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hX
    rw [hd]
    clear hX hd
    induction d with
    | zero => simp
    | succ d ih =>
      unfold shiftTwoCorrelation at ih ⊢
      rw [Nat.add_succ, Finset.sum_range_succ, hzero_ge (N₀ + d) (by omega), add_zero]
      exact ih
  let M : ℝ := shiftTwoCorrelation a N₀
  have htend0 :
      Filter.Tendsto (fun X : ℕ => M / (X : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := M)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hev_eq :
      (fun X : ℕ => shiftTwoCorrelation a X / (X : ℝ)) =ᶠ[Filter.atTop]
        (fun X : ℕ => M / (X : ℝ)) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨N₀, fun X hX => by rw [hconst X hX]⟩
  have htend_zero :
      Filter.Tendsto (fun X : ℕ => shiftTwoCorrelation a X / (X : ℝ))
        Filter.atTop (nhds 0) :=
    htend0.congr' hev_eq.symm
  have hc0 : c = 0 := tendsto_nhds_unique htend htend_zero
  linarith

/-- Direct specialization to prime-supported weights: assuming `shiftTwoCorrelation a X / X → c > 0`
for any `a` supported on primes directly forces `TwinPrimeConjecture`. -/
theorem assumed_traceLimit_forces_twinPrimeConjecture {a : ℕ → ℝ}
    (hsupp : ∀ n : ℕ, a n ≠ 0 → n.Prime) {c : ℝ} (hc : 0 < c)
    (htend : Filter.Tendsto (fun X : ℕ => shiftTwoCorrelation a X / (X : ℝ))
      Filter.atTop (nhds c)) :
    TwinPrimeConjecture := by
  have hinf := infinite_shiftTwo_support_of_tendsto_pos hc htend
  refine hinf.mono ?_
  rintro n ⟨hn, hn2⟩
  exact ⟨hsupp n hn, hsupp (n + 2) hn2⟩

end TruthMines.TwinPrimeSieveAndParityBarriers
