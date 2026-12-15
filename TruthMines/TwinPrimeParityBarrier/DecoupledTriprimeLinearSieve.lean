module

public import TruthMines.TwinPrimeParityBarrier.ConcreteDyadicHyperbolaTiling
public import TruthMines.TwinPrimeParityBarrier.RegimeIICrossingCollarCollapse

/-!
# Nontrivial Well-Factorable Upper-Bound Sieve Witness and Uncoupled Type-II Bilinear Decoupling of `orderedTriprimeTriples`

This module resolves two structural gaps in the Chen-switched triprime linear-sieve upper bound:

1. **Nontrivial Well-Factorable Upper-Bound Sieve Witness (`brunPairSieveWeight`,
   `brunPairSieveWeight_sum_eq_quadratic`, `brunPairSieveWeight_sieve_nonneg`,
   `brunPairSieveWeight_sieve_eq_one_of_prime_gt`,
   `brunPairSieveWeight_sieve_eq_zero_of_card_one_or_two`,
   `isWellFactorable_brunPairSieveWeight`)**:
   Constructs the explicit 2-step odd Brun upper-bound weight `brunPairSieveWeight y` supported on
   `{1} ∪ Primes[3, y] ∪ OrderedSemiprimes[3, y]`, proving that:
   - its divisor sum equals `((m - 1) * (m - 2)) / 2 ≥ 0` where `m` is the number of odd prime
     divisors `≤ y` of `n`;
   - it equals `1` on every prime `p > max 2 y`;
   - it **strictly vanishes (`= 0`)** on every integer divisible by `1` or `2` distinct odd primes
     `≤ y` (achieving genuine sieve annihilation, unlike the trivial `1_{d = 1}` weight); and
   - it satisfies `IsOddWellFactorable Q (brunPairSieveWeight y)` whenever `1 ≤ y` and
     `(y : ℝ)^4 ≤ Q` (both well-factorable and supported strictly on odd moduli).
   - **Honest main-term caveat**: `brunPairSieveWeight` is a structural non-vacuity witness for
     `(IsOddWellFactorable, hnn, hprime)` only; because it truncates at `ω(d) ≤ 2`, its main-term
     density `1 - ∑_{3 ≤ p ≤ y} 1/(p-1) + ∑_{3 ≤ p₁ < p₂ ≤ y} 1/((p₁-1)(p₂-1)) ~ (log log y)² / 2`
     diverges as `y → ∞` rather than decaying to `O(1 / log N)`. Achieving the `O(1 / log N)`
     main-term bound (`E_switch_main = o(W)`) requires the full odd-supported Rosser–Iwaniec
     linear upper-bound sieve (Iwaniec 1980, *Acta Arith.* 37).

2. **Modulus-2 (`δ₂`) Obstruction, `IsOddWellFactorable`, and Exact Box-Count Loss
   (`IsOddWellFactorable`, `isWellFactorable_delta_two`, `triprimeDecoupledDiscrepancy_at_two`,
   `triprimeDecoupledBoxes_card_le`, `abs_sum_triprimeDecoupledDiscrepancy_le_of_boxBound`)**:
   - Proves that `δ₂` is `IsWellFactorable Q` for every `Q ≥ 4`, yet `triprimeDecoupledDiscrepancy`
     at `d = 2` equals `-((triprimeBoxTriples z N b).card : ℝ)` whenever `3 ≤ z` and
     `2 ≤ triQ₁ N b` (because every triprime product `q₁ * q₂ * q₃` is odd while `φ(2) = 1`).
   - Restricting both the sieve weight and the remainder quantifier to `IsOddWellFactorable`
     (`lam d = 0` for all even `d`) eliminates the `d = 2` obstruction while remaining exact for
     odd shifts `q₁ * q₂ * q₃ - 2`.
   - Proves `(triprimeDecoupledBoxes D N).card ≤ (Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2`
     (`O((log N)^{38})`), so per-box well-factorable Type-II equidistribution with arbitrary
     power-of-`log` saving sums across all decoupled boxes with only polynomial-in-`log` loss.
     (Note: decoupling `(q₁ * q₂) × q₃` allows `q₃` up to `N^{0.46} > N^{0.40}`, hitting the
     `N_short ≤ x^{2/5}` short-variable barrier of Maynard II `arXiv:2006.07088`, Proposition 5.1
     and the `N_short * Q < x` barrier of BFI 1986, Theorem 1 at `θ_switch = 0.54`; Module #35
     `ShortPrimeTriprimeMaynardIIBridge.lean` upgrades this to the short-prime decoupling
     `q₁ × (q₂ * q₃)` where every box satisfies `(triQ₂ N b) ^ 3 ≤ N + 2`, keeping `q₁ < N^{2/5}`
     and `q₁ ≤ (N + 2)^{1/3}` unconditionally across 100% of boxes.)

2. **Fine-Dyadic Bilinear Decoupling of `q₂ ≤ q₃` and `z + 2 < q₁ q₂ q₃ ≤ N + 2` with
   Unconditional `o(W)` Boundary Discharge (`triprimeDecoupledBoxes`, `triprimeSemiprimeCoeff`,
   `triprimeUncoveredTriples`, `eventually_triprimeUncoveredTriples_card_lt`,
   `siftedTriprimeShifts_card_le_decoupledMain_add_wellFactorableDisp`)**:
   Decomposes `orderedTriprimeTriples` into pairwise-disjoint interior 2D fine boxes `(L₁, L₂] × (Q₁, Q₂]`
   on `(l = q₁ * q₂, q₃)` where the semiprime coefficient `0 ≤ α_b(l) ≤ 1` enforces `q₂ ≤ Q₁`
   (completely decoupling `q₃ ∈ (Q₁, Q₂] ∩ ℙ` from `l` and `q₂`), discharges the uncovered diagonal
   (`q₂ ≈ q₃`) and upper-hyperbola (`l * q₃ ≈ N + 2`) boundary triples **unconditionally** to
   `O(N / (log N)^{16}) = o(W)`, and splits the interior linear-sieve sum into its explicit
   `1 / φ(d)` main term plus the pure uncoupled Type-II bilinear progression discrepancy gated by
   `IsWellFactorable (D_switch N : ℝ) (lamPlus N)` at explicit level `D_switch`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Uniqueness of Ordered Semiprime Factorizations & Nontrivial Well-Factorable Witness -/

/-- Uniqueness of ordered semiprime factorization: if `q₁ ≤ q₂` and `p₁ ≤ p₂` are primes with
`q₁ * q₂ = p₁ * p₂`, then `(q₁, q₂) = (p₁, p₂)`. -/
theorem ordered_semiprime_unique
    {q₁ q₂ p₁ p₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hq : q₁ ≤ q₂)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp : p₁ ≤ p₂)
    (hmul : q₁ * q₂ = p₁ * p₂) :
    q₁ = p₁ ∧ q₂ = p₂ := by
  have h1 : p₁ ≤ q₁ := by
    have hdvd : q₁ ∣ p₁ * p₂ := ⟨q₂, hmul.symm⟩
    rcases hq₁.dvd_mul.mp hdvd with hqp₁ | hqp₂
    · have := ((Nat.dvd_prime hp₁).mp hqp₁).resolve_left hq₁.ne_one; omega
    · have := ((Nat.dvd_prime hp₂).mp hqp₂).resolve_left hq₁.ne_one; omega
  have h2 : q₁ ≤ p₁ := by
    have hdvd : p₁ ∣ q₁ * q₂ := ⟨p₂, hmul⟩
    rcases hp₁.dvd_mul.mp hdvd with hpq₁ | hpq₂
    · have := ((Nat.dvd_prime hq₁).mp hpq₁).resolve_left hp₁.ne_one; omega
    · have := ((Nat.dvd_prime hq₂).mp hpq₂).resolve_left hp₁.ne_one; omega
  have heq₁ : q₁ = p₁ := le_antisymm h2 h1
  subst heq₁
  exact ⟨rfl, mul_left_cancel₀ hq₁.ne_zero hmul⟩

/-- Odd prime divisors of `n` in `[3, y]`. -/
def smallOddPrimeFactors (y n : ℕ) : Finset ℕ :=
  (Finset.Icc 3 y).filter (fun p => Nat.Prime p ∧ p ∣ n)

/-- Ordered pairs `(p₁, p₂)` of odd primes `3 ≤ p₁ < p₂ ≤ y`. -/
def smallOddPrimePairs (y : ℕ) : Finset (ℕ × ℕ) :=
  let P := (Finset.Icc 3 y).filter Nat.Prime
  (P ×ˢ P).filter (fun pq => pq.1 < pq.2)

/-- Ordered odd semiprimes `p₁ * p₂` (`3 ≤ p₁ < p₂ ≤ y`). -/
def smallOddSemiprimes (y : ℕ) : Finset ℕ :=
  (smallOddPrimePairs y).image (fun pq => pq.1 * pq.2)

/-- Explicit 2-step odd Brun upper-bound sieve weight supported on `{1} ∪ Primes[3, y] ∪ Semiprimes[3, y]`. -/
def brunPairSieveWeight (y d : ℕ) : ℝ :=
  if d = 1 then 1
  else if d ∈ (Finset.Icc 3 y).filter Nat.Prime then -1
  else if d ∈ smallOddSemiprimes y then 1
  else 0

theorem abs_brunPairSieveWeight_le_one (y d : ℕ) :
    |brunPairSieveWeight y d| ≤ 1 := by
  unfold brunPairSieveWeight
  split_ifs <;> norm_num

theorem brunPairSieveWeight_eq_zero_of_invalid {y d : ℕ} (hy : 1 ≤ y)
    (h : d = 0 ∨ y ^ 2 < d) :
    brunPairSieveWeight y d = 0 := by
  unfold brunPairSieveWeight
  rcases h with rfl | hgt
  · have h0_not_p : 0 ∉ (Finset.Icc 3 y).filter Nat.Prime := by simp
    have h0_not_s : 0 ∉ smallOddSemiprimes y := by
      unfold smallOddSemiprimes smallOddPrimePairs
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      rintro ⟨⟨p₁, p₂⟩, ⟨⟨⟨hp₁, _⟩, _⟩, _⟩, hmul⟩
      dsimp at hp₁ hmul
      have : 0 < p₁ * p₂ := by
        have hp₂ : 3 < p₂ := by omega
        exact Nat.mul_pos (by omega) (by omega)
      omega
    simp [h0_not_p, h0_not_s]
  · have hy_le_sq : y ≤ y ^ 2 := by nlinarith
    have hd_ne1 : d ≠ 1 := by
      have : 1 ≤ y ^ 2 := by nlinarith
      omega
    have hd_not_p : d ∉ (Finset.Icc 3 y).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hd_not_s : d ∉ smallOddSemiprimes y := by
      unfold smallOddSemiprimes smallOddPrimePairs
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      rintro ⟨⟨p₁, p₂⟩, ⟨⟨⟨⟨_, hp₁y⟩, _⟩, ⟨⟨_, hp₂y⟩, _⟩⟩, _⟩, rfl⟩
      dsimp at hp₁y hp₂y hgt
      have : p₁ * p₂ ≤ y * y := Nat.mul_le_mul hp₁y hp₂y
      have : y ^ 2 = y * y := sq y
      omega
    simp [hd_ne1, hd_not_p, hd_not_s]

private lemma card_lt_pairs_mul_two_add_card (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter (fun pq => pq.1 < pq.2)).card + S.card = S.card ^ 2 := by
  let L := (S ×ˢ S).filter (fun pq => pq.1 < pq.2)
  let G := (S ×ˢ S).filter (fun pq => pq.2 < pq.1)
  let D := (S ×ˢ S).filter (fun pq => pq.1 = pq.2)
  have hLG_eq : G.card = L.card := by
    refine Finset.card_bij (fun pq _ => (pq.2, pq.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      rcases Finset.mem_filter.mp h with ⟨hp, hlt⟩
      rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      rcases Prod.mk.injEq _ _ _ _ ▸ h with ⟨rfl, rfl⟩; rfl
    · rintro ⟨a, b⟩ h
      rcases Finset.mem_filter.mp h with ⟨hp, hlt⟩
      rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hlt⟩, rfl⟩
  have hD_eq : D.card = S.card := by
    refine Finset.card_bij (fun pq _ => pq.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
      dsimp at h
      have he₁ : a₁ = b₁ := (Finset.mem_filter.mp h₁).2
      have he₂ : a₂ = b₂ := (Finset.mem_filter.mp h₂).2
      subst h; subst he₁; subst he₂; rfl
    · intro a ha
      exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have hdisj₁ : Disjoint L G := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    have l1 := (Finset.mem_filter.mp h1).2; have l2 := (Finset.mem_filter.mp h2).2
    dsimp at l1 l2; omega
  have hdisj₂ : Disjoint (L ∪ G) D := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    have e2 := (Finset.mem_filter.mp h2).2; dsimp at e2
    rcases Finset.mem_union.mp h1 with hl | hg
    · have l1 := (Finset.mem_filter.mp hl).2; dsimp at l1; omega
    · have g1 := (Finset.mem_filter.mp hg).2; dsimp at g1; omega
  have hunion : L ∪ G ∪ D = S ×ˢ S := by
    ext ⟨a, b⟩
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · simp only [ha, hb, and_self, true_and, iff_true]
        rcases lt_trichotomy a b with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr h)
      · simp [ha, hb]
    · simp [ha]
  have hcard_prod : (S ×ˢ S).card = S.card ^ 2 := by
    rw [Finset.card_product, sq]
  have hcard_u : (L ∪ G ∪ D).card = (S ×ˢ S).card := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
    hLG_eq, hD_eq, hcard_prod] at hcard_u
  change 2 * L.card + S.card = S.card ^ 2
  omega

/-- **Exact Quadratic Sieve Evaluation of `brunPairSieveWeight`**:
Whenever `1 ≤ D_switch` and `y ^ 2 ≤ D_switch`, for every `n : ℕ`,
`∑_{d = 1}^{D_switch} [d ∣ n] * brunPairSieveWeight y d = ((m - 1) * (m - 2)) / 2`, where
`m = (smallOddPrimeFactors y n).card`. -/
theorem brunPairSieveWeight_sum_eq_quadratic
    {y D_switch : ℕ} (hDs : 1 ≤ D_switch) (hyD : y ^ 2 ≤ D_switch) (n : ℕ) :
    (∑ d ∈ Finset.Icc 1 D_switch, if d ∣ n then brunPairSieveWeight y d else 0) =
      ((((smallOddPrimeFactors y n).card : ℝ) - 1) *
        (((smallOddPrimeFactors y n).card : ℝ) - 2)) / 2 := by
  let P_all := (Finset.Icc 3 y).filter Nat.Prime
  let S_all := smallOddSemiprimes y
  have h1_not_P : (1 : ℕ) ∉ P_all := by
    simp only [P_all, Finset.mem_filter, Finset.mem_Icc]; omega
  have h1_not_S : (1 : ℕ) ∉ S_all := by
    unfold S_all smallOddSemiprimes smallOddPrimePairs
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    rintro ⟨⟨p₁, p₂⟩, ⟨⟨⟨⟨hp₁, _⟩, _⟩, _⟩, hlt⟩, hmul⟩
    dsimp at hp₁ hlt hmul
    have h9 : 3 * 3 ≤ p₁ * p₂ := Nat.mul_le_mul hp₁ (by omega)
    omega
  have hdisj_PS : Disjoint P_all S_all := by
    rw [Finset.disjoint_left]
    intro p hp hs
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    unfold S_all smallOddSemiprimes smallOddPrimePairs at hs
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hs
    rcases hs with ⟨⟨p₁, p₂⟩, ⟨⟨⟨⟨hp₁, _⟩, _⟩, ⟨⟨hp₂, _⟩, _⟩⟩, hlt⟩, hmul⟩
    dsimp at hp₁ hp₂ hlt hmul
    have hp₁_dvd : p₁ ∣ p := ⟨p₂, hmul.symm⟩
    rcases (Nat.dvd_prime hpr).mp hp₁_dvd with rfl | rfl
    · omega
    · have : p₁ * 1 < p₁ * p₂ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  have hy_le_D : y ≤ D_switch := by
    have : y ≤ y ^ 2 := by
      rcases Nat.eq_zero_or_pos y with rfl | hy1
      · simp
      · calc y = y * 1 := (mul_one y).symm
          _ ≤ y * y := Nat.mul_le_mul_left y hy1
          _ = y ^ 2 := (sq y).symm
    exact this.trans hyD
  have hP_sub : P_all ⊆ Finset.Icc 1 D_switch := by
    intro p hp
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨hp3, hpy⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hpy.trans hy_le_D⟩
  have hS_sub : S_all ⊆ Finset.Icc 1 D_switch := by
    intro s hs
    unfold S_all smallOddSemiprimes smallOddPrimePairs at hs
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hs
    rcases hs with ⟨⟨p₁, p₂⟩, ⟨⟨⟨⟨hp₁3, hp₁y⟩, _⟩, ⟨⟨hp₂3, hp₂y⟩, _⟩⟩, _⟩, rfl⟩
    dsimp at hp₁3 hp₁y hp₂3 hp₂y
    refine Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩
    calc p₁ * p₂ ≤ y * y := Nat.mul_le_mul hp₁y hp₂y
      _ = y ^ 2 := (sq y).symm
      _ ≤ D_switch := hyD
  -- Decompose `brunPairSieveWeight y d = (if d = 1 then 1 else 0) - (if d ∈ P_all then 1 else 0) + (if d ∈ S_all then 1 else 0)`:
  have hpt : ∀ d ∈ Finset.Icc 1 D_switch,
      (if d ∣ n then brunPairSieveWeight y d else 0) =
        (if d = 1 ∧ d ∣ n then (1 : ℝ) else 0) -
          (if d ∈ P_all ∧ d ∣ n then (1 : ℝ) else 0) +
          (if d ∈ S_all ∧ d ∣ n then (1 : ℝ) else 0) := by
    intro d _
    unfold brunPairSieveWeight
    change (if d ∣ n then
        (if d = 1 then (1 : ℝ) else if d ∈ P_all then -1 else if d ∈ S_all then 1 else 0)
      else 0) = _
    by_cases hdn : d ∣ n
    · by_cases hd1 : d = 1
      · subst hd1; simp [h1_not_P, h1_not_S]
      · by_cases hdP : d ∈ P_all
        · have hdnotS : d ∉ S_all := Finset.disjoint_left.mp hdisj_PS hdP
          simp [hdn, hd1, hdP, hdnotS]
        · by_cases hdS : d ∈ S_all <;> simp [hdn, hd1, hdP, hdS]
    · simp [hdn]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- Term 1: `{1}`
  have hterm1 :
      (∑ d ∈ Finset.Icc 1 D_switch, if d = 1 ∧ d ∣ n then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hd1; simp [hd1]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hDs⟩) hnot
  -- Term 2: `smallOddPrimeFactors y n`
  have hterm2 :
      (∑ d ∈ Finset.Icc 1 D_switch, if d ∈ P_all ∧ d ∣ n then (1 : ℝ) else 0) =
        ((smallOddPrimeFactors y n).card : ℝ) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 D_switch).filter (fun d => d ∈ P_all ∧ d ∣ n) =
        smallOddPrimeFactors y n := by
      ext p
      simp only [smallOddPrimeFactors, P_all, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨⟨hp3, hpy⟩, hpr⟩, hpn⟩; exact ⟨⟨hp3, hpy⟩, hpr, hpn⟩
      · rintro ⟨⟨hp3, hpy⟩, hpr, hpn⟩
        exact ⟨⟨by omega, hpy.trans hy_le_D⟩, ⟨⟨hp3, hpy⟩, hpr⟩, hpn⟩
    rw [hfilt]
    simp
  -- Term 3: ordered pairs of distinct primes in `smallOddPrimeFactors y n`
  have hterm3 :
      (∑ d ∈ Finset.Icc 1 D_switch, if d ∈ S_all ∧ d ∣ n then (1 : ℝ) else 0) =
        (((smallOddPrimeFactors y n).card : ℝ) *
          (((smallOddPrimeFactors y n).card : ℝ) - 1)) / 2 := by
    rw [← Finset.sum_filter]
    let Pn := smallOddPrimeFactors y n
    let Pairs_n := (Pn ×ˢ Pn).filter (fun pq => pq.1 < pq.2)
    have himg_eq :
        (Finset.Icc 1 D_switch).filter (fun d => d ∈ S_all ∧ d ∣ n) =
          Pairs_n.image (fun pq => pq.1 * pq.2) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨_, hs_S, hsn⟩
        unfold S_all smallOddSemiprimes smallOddPrimePairs at hs_S
        rcases Finset.mem_image.mp hs_S with ⟨⟨p₁, p₂⟩, hpq, rfl⟩
        rcases Finset.mem_filter.mp hpq with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨hp₁, hp₂⟩
        rcases Finset.mem_filter.mp hp₁ with ⟨hI₁, hpr₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hI₂, hpr₂⟩
        dsimp at hlt hsn ⊢
        have hp₁n : p₁ ∣ n := dvd_trans (dvd_mul_right p₁ p₂) hsn
        have hp₂n : p₂ ∣ n := dvd_trans (dvd_mul_left p₂ p₁) hsn
        refine ⟨(p₁, p₂), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hI₁, hpr₁, hp₁n⟩,
              Finset.mem_filter.mpr ⟨hI₂, hpr₂, hp₂n⟩⟩, hlt⟩
      · rintro ⟨⟨p₁, p₂⟩, hpq, rfl⟩
        rcases Finset.mem_filter.mp hpq with ⟨hprod, hlt⟩
        rcases Finset.mem_product.mp hprod with ⟨hp₁, hp₂⟩
        rcases Finset.mem_filter.mp hp₁ with ⟨hI₁, hpr₁, hp₁n⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨hI₂, hpr₂, hp₂n⟩
        dsimp at hlt ⊢
        have hs_in_S : p₁ * p₂ ∈ S_all := by
          unfold S_all smallOddSemiprimes smallOddPrimePairs
          exact Finset.mem_image.mpr
            ⟨(p₁, p₂), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hI₁, hpr₁⟩, Finset.mem_filter.mpr ⟨hI₂, hpr₂⟩⟩, hlt⟩, rfl⟩
        have hcop : Nat.Coprime p₁ p₂ :=
          hpr₁.coprime_iff_not_dvd.mpr fun hdiv => by
            have := ((Nat.dvd_prime hpr₂).mp hdiv).resolve_left hpr₁.ne_one
            omega
        exact ⟨hS_sub hs_in_S, hs_in_S, hcop.mul_dvd_of_dvd_of_dvd hp₁n hp₂n⟩
    have hinj_pairs : Set.InjOn (fun pq : ℕ × ℕ => pq.1 * pq.2) (Pairs_n : Set (ℕ × ℕ)) := by
      rintro ⟨q₁, q₂⟩ hq ⟨p₁, p₂⟩ hp hmul
      rcases Finset.mem_filter.mp hq with ⟨hq_prod, hq_lt⟩
      rcases Finset.mem_product.mp hq_prod with ⟨hq₁_m, hq₂_m⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_lt⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hp₁_m, hp₂_m⟩
      dsimp at hq_lt hp_lt hmul
      rcases ordered_semiprime_unique
        (Finset.mem_filter.mp hq₁_m).2.1 (Finset.mem_filter.mp hq₂_m).2.1 hq_lt.le
        (Finset.mem_filter.mp hp₁_m).2.1 (Finset.mem_filter.mp hp₂_m).2.1 hp_lt.le hmul with
        ⟨rfl, rfl⟩
      rfl
    rw [himg_eq]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_image_of_injOn hinj_pairs]
    have hsq_id := card_lt_pairs_mul_two_add_card Pn
    have hcast : 2 * (Pairs_n.card : ℝ) + (Pn.card : ℝ) = (Pn.card : ℝ) ^ 2 := by
      exact_mod_cast hsq_id
    dsimp [Pn] at hcast
    linarith
  rw [hterm1, hterm2, hterm3]
  ring

/-- Nonnegativity of the `brunPairSieveWeight` upper-bound sieve on **every** integer `n : ℕ`. -/
theorem brunPairSieveWeight_sieve_nonneg
    {y D_switch : ℕ} (hDs : 1 ≤ D_switch) (hyD : y ^ 2 ≤ D_switch) (n : ℕ) :
    0 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ n then brunPairSieveWeight y d else 0 := by
  rw [brunPairSieveWeight_sum_eq_quadratic hDs hyD n]
  let m : ℕ := (smallOddPrimeFactors y n).card
  rcases lt_or_ge m 1 with hm0 | hm1
  · have hm_eq : m = 0 := by omega
    change 0 ≤ (((m : ℝ) - 1) * ((m : ℝ) - 2)) / 2
    rw [hm_eq]; norm_num
  · rcases eq_or_lt_of_le hm1 with hm_eq1 | hm2
    · change 0 ≤ (((m : ℝ) - 1) * ((m : ℝ) - 2)) / 2
      rw [← hm_eq1]; norm_num
    · have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      change 0 ≤ (((m : ℝ) - 1) * ((m : ℝ) - 2)) / 2
      nlinarith

/-- Exact `= 1` sieve normalization on every prime `p > y`. -/
theorem brunPairSieveWeight_sieve_eq_one_of_prime_gt
    {y D_switch p : ℕ} (hDs : 1 ≤ D_switch) (hyD : y ^ 2 ≤ D_switch)
    (hp : Nat.Prime p) (hgt : y < p) :
    (∑ d ∈ Finset.Icc 1 D_switch, if d ∣ p then brunPairSieveWeight y d else 0) = 1 := by
  rw [brunPairSieveWeight_sum_eq_quadratic hDs hyD p]
  have hempty : smallOddPrimeFactors y p = ∅ := by
    unfold smallOddPrimeFactors
    rw [Finset.filter_eq_empty_iff]
    intro q hq ⟨hq_pr, hqp⟩
    have hqy : q ≤ y := (Finset.mem_Icc.mp hq).2
    rcases (Nat.dvd_prime hp).mp hqp with rfl | rfl
    · exact hq_pr.ne_one rfl
    · omega
  rw [hempty]
  norm_num

/-- **Genuine Nontrivial Sieve Annihilation**:
Unlike the trivial weight `1_{d = 1}`, `brunPairSieveWeight y` **strictly annihilates (`= 0`)**
every integer `n` having `1` or `2` distinct odd prime factors in `[3, y]`. -/
theorem brunPairSieveWeight_sieve_eq_zero_of_card_one_or_two
    {y D_switch n : ℕ} (hDs : 1 ≤ D_switch) (hyD : y ^ 2 ≤ D_switch)
    (hcard : (smallOddPrimeFactors y n).card = 1 ∨ (smallOddPrimeFactors y n).card = 2) :
    (∑ d ∈ Finset.Icc 1 D_switch, if d ∣ n then brunPairSieveWeight y d else 0) = 0 := by
  rw [brunPairSieveWeight_sum_eq_quadratic hDs hyD n]
  rcases hcard with h1 | h2
  · rw [h1]; norm_num
  · rw [h2]; norm_num

/-- **Well-Factorability of `brunPairSieveWeight y` at Any Level `Q ≥ y^4`**:
Whenever `1 ≤ y` and `(y : ℝ) ^ 4 ≤ Q`, `brunPairSieveWeight y` satisfies `IsWellFactorable Q`. -/
theorem isWellFactorable_brunPairSieveWeight
    {y : ℕ} {Q : ℝ} (hy : 1 ≤ y) (hQ : (y : ℝ) ^ 4 ≤ Q) :
    IsWellFactorable Q (brunPairSieveWeight y) := by
  have hy_r : (1 : ℝ) ≤ (y : ℝ) := Nat.one_le_cast.mpr hy
  have hy2_le_y4 : (y : ℝ) ^ 2 ≤ (y : ℝ) ^ 4 := pow_le_pow_right₀ hy_r (by decide)
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases hd with rfl | hgt
    · exact brunPairSieveWeight_eq_zero_of_invalid hy (Or.inl rfl)
    · refine brunPairSieveWeight_eq_zero_of_invalid hy (Or.inr ?_)
      have hlt_r : ((y ^ 2 : ℕ) : ℝ) < (d : ℝ) := by
        push_cast; linarith
      exact_mod_cast hlt_r
  · intro Q₁ Q₂ hQ₁ hQ₂ hQ_mul
    let δ₁ : ℕ → ℝ := fun d => if d = 1 then 1 else 0
    have hδ_bound : ∀ X : ℝ, 1 ≤ X → ∀ d : ℕ, |δ₁ d| ≤ 1 ∧ ((d = 0 ∨ X < (d : ℝ)) → δ₁ d = 0) := by
      intro X hX d
      dsimp [δ₁]
      refine ⟨by split_ifs <;> norm_num, fun hd => ?_⟩
      rcases hd with rfl | hgt
      · simp
      · have hne1 : d ≠ 1 := by intro h1; subst h1; norm_num at hgt; linarith
        simp [hne1]
    have h_or : (y : ℝ) ^ 2 ≤ Q₁ ∨ (y : ℝ) ^ 2 ≤ Q₂ := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hlt₁, hlt₂⟩
      have hmul_lt : Q₁ * Q₂ < (y : ℝ) ^ 2 * (y : ℝ) ^ 2 :=
        mul_lt_mul'' hlt₁ hlt₂ (by positivity) (by positivity)
      have : (y : ℝ) ^ 2 * (y : ℝ) ^ 2 = (y : ℝ) ^ 4 := by ring
      linarith
    rcases h_or with hle₁ | hle₂
    · refine ⟨brunPairSieveWeight y, δ₁, ?_, hδ_bound Q₂ hQ₂, ?_⟩
      · intro d₁
        refine ⟨abs_brunPairSieveWeight_le_one y d₁, fun hd => ?_⟩
        rcases hd with rfl | hgt
        · exact brunPairSieveWeight_eq_zero_of_invalid hy (Or.inl rfl)
        · refine brunPairSieveWeight_eq_zero_of_invalid hy (Or.inr ?_)
          have hlt_r : ((y ^ 2 : ℕ) : ℝ) < (d₁ : ℝ) := by push_cast; linarith
          exact_mod_cast hlt_r
      · intro d hd1
        rw [Finset.sum_eq_single (d, 1)]
        · simp [δ₁]
        · rintro ⟨a, b⟩ hab hne
          have hmul : a * b = d := (Nat.mem_divisorsAntidiagonal.mp hab).1
          have hb_ne1 : b ≠ 1 := by
            intro hb1; subst hb1; rw [mul_one] at hmul; subst hmul; exact hne rfl
          simp [δ₁, hb_ne1]
        · intro hnot
          exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one d, by omega⟩) hnot
    · refine ⟨δ₁, brunPairSieveWeight y, hδ_bound Q₁ hQ₁, ?_, ?_⟩
      · intro d₂
        refine ⟨abs_brunPairSieveWeight_le_one y d₂, fun hd => ?_⟩
        rcases hd with rfl | hgt
        · exact brunPairSieveWeight_eq_zero_of_invalid hy (Or.inl rfl)
        · refine brunPairSieveWeight_eq_zero_of_invalid hy (Or.inr ?_)
          have hlt_r : ((y ^ 2 : ℕ) : ℝ) < (d₂ : ℝ) := by push_cast; linarith
          exact_mod_cast hlt_r
      · intro d hd1
        rw [Finset.sum_eq_single (1, d)]
        · simp [δ₁]
        · rintro ⟨a, b⟩ hab hne
          have hmul : a * b = d := (Nat.mem_divisorsAntidiagonal.mp hab).1
          have ha_ne1 : a ≠ 1 := by
            intro ha1; subst ha1; rw [one_mul] at hmul; subst hmul; exact hne rfl
          simp [δ₁, ha_ne1]
        · intro hnot
          exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul d, by omega⟩) hnot

/-! ### Part 2: Fine-Dyadic 2D Decoupling of `orderedTriprimeTriples` & Unconditional `o(W)` Boundary Discharge -/

/-- Power-of-2 lower shell exponent `⌊0.52 * log₂ N⌋` for `l = q₁ * q₂ ≥ z^2`. -/
def triLCutoffExp (N : ℕ) : ℕ :=
  (52 * Nat.log 2 N) / 100

/-- Power-of-2 lower shell exponent `⌊0.26 * log₂ N⌋` for `q₃ ≥ z`. -/
def triQCutoffExp (N : ℕ) : ℕ :=
  (26 * Nat.log 2 N) / 100

/-- Left `l`-endpoint of decoupled triprime cell `b`. -/
def triL₁ (N b : ℕ) : ℕ :=
  let q := decodeBoxIdx b
  dyadSubLo (fineSubdivExp N) q.1.1 q.1.2

/-- Right `l`-endpoint of decoupled triprime cell `b`. -/
def triL₂ (N b : ℕ) : ℕ :=
  let q := decodeBoxIdx b
  dyadSubHi (fineSubdivExp N) q.1.1 q.1.2

/-- Left `q₃`-endpoint of decoupled triprime cell `b`. -/
def triQ₁ (N b : ℕ) : ℕ :=
  let q := decodeBoxIdx b
  dyadSubLo (fineSubdivExp N) q.2.1 q.2.2

/-- Right `q₃`-endpoint of decoupled triprime cell `b`. -/
def triQ₂ (N b : ℕ) : ℕ :=
  let q := decodeBoxIdx b
  dyadSubHi (fineSubdivExp N) q.2.1 q.2.2

open Classical in
/-- Interior decoupled 2D boxes `(L₁, L₂] × (Q₁, Q₂]` covering `(l = q₁ * q₂, q₃)` inside `(D + 2, N + 2]`. -/
noncomputable def triprimeDecoupledBoxes (D N : ℕ) : Finset ℕ :=
  let lShells := Finset.Icc (triLCutoffExp N) (Nat.log 2 (N + 2))
  let qShells := Finset.Icc (triQCutoffExp N) (Nat.log 2 (N + 2))
  let subs := Finset.range (fineSubdivStep N)
  let grid := ((lShells ×ˢ subs) ×ˢ (qShells ×ˢ subs)).image
    (fun p => encodeBoxIdx p.1.1 p.1.2 p.2.1 p.2.2)
  grid.filter fun b =>
    D + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) ∧ triL₂ N b * triQ₂ N b ≤ N + 2

/-- Decoupled semiprime indicator `α_b(l) ∈ {0, 1}` on box `b`: counts `(q₁, q₂) ∈ orderedTriprimeBasePairs z N`
with **`q₂ ≤ triQ₁ N b`** and `q₁ * q₂ = l` (completely independent of `q₃`). -/
def triprimeSemiprimeCoeff (z N b l : ℕ) : ℝ :=
  ((((orderedTriprimeBasePairs z N).filter
    (fun pq => pq.2 ≤ triQ₁ N b ∧ pq.1 * pq.2 = l)).card : ℕ) : ℝ)

/-- Every `triprimeSemiprimeCoeff z N b l` lies in `[0, 1]` by `ordered_semiprime_unique`. -/
theorem triprimeSemiprimeCoeff_bounds (z N b l : ℕ) :
    0 ≤ triprimeSemiprimeCoeff z N b l ∧ triprimeSemiprimeCoeff z N b l ≤ 1 := by
  unfold triprimeSemiprimeCoeff
  refine ⟨Nat.cast_nonneg _, ?_⟩
  suffices hcard :
      ((orderedTriprimeBasePairs z N).filter
        (fun pq => pq.2 ≤ triQ₁ N b ∧ pq.1 * pq.2 = l)).card ≤ 1 by
    exact_mod_cast hcard
  rw [Finset.card_le_one]
  rintro ⟨q₁, q₂⟩ hq ⟨p₁, p₂⟩ hp
  rcases Finset.mem_filter.mp hq with ⟨hq_base, _, hq_mul⟩
  rcases Finset.mem_filter.mp hp with ⟨hp_base, _, hp_mul⟩
  simp only [orderedTriprimeBasePairs, Finset.mem_filter] at hq_base hp_base
  rcases ordered_semiprime_unique hq_base.2.1 hq_base.2.2.1 hq_base.2.2.2.1
    hp_base.2.1 hp_base.2.2.1 hp_base.2.2.2.1 (hq_mul.trans hp_mul.symm) with ⟨rfl, rfl⟩
  rfl

/-- Triprime triples covered by decoupled interior box `b` (`q₂ ≤ triQ₁ N b < q₃`). -/
def triprimeBoxTriples (z N b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (((orderedTriprimeBasePairs z N).filter
    (fun pq => pq.1 * pq.2 ∈ Finset.Ioc (triL₁ N b) (triL₂ N b) ∧ pq.2 ≤ triQ₁ N b)) ×ˢ
    ((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter Nat.Prime)).image
    (fun p => (p.1.1, p.1.2, p.2))

/-- Uncovered boundary triples in `orderedTriprimeTriples z D N` outside all decoupled boxes. -/
noncomputable def triprimeUncoveredTriples (z D N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  orderedTriprimeTriples z D N \
    (triprimeDecoupledBoxes D N).biUnion (triprimeBoxTriples z N)

/-- **Exact Uncoupled Type-II Bilinear Identity on Every Interior Box `b`**:
On each `b ∈ triprimeDecoupledBoxes D N`, the coupled divisibility count `d ∣ q₁ q₂ q₃ - 2` over
`triprimeBoxTriples z N b` equals the **pure uncoupled rectangle sum** over
`l ∈ Ioc (triL₁ N b) (triL₂ N b)` and primes `q₃ ∈ Ioc (triQ₁ N b) (triQ₂ N b)`. -/
theorem triprimeBoxTriples_dvd_card_eq_decoupledBilinear
    (z N b d : ℕ) :
    (((triprimeBoxTriples z N b).filter
      (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) =
      ∑ l ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
        triprimeSemiprimeCoeff z N b l *
          ((((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
            (fun q₃ => Nat.Prime q₃ ∧ d ∣ (l * q₃ - 2))).card : ℕ) : ℝ) := by
  let Base_b := (orderedTriprimeBasePairs z N).filter
    (fun pq => pq.1 * pq.2 ∈ Finset.Ioc (triL₁ N b) (triL₂ N b) ∧ pq.2 ≤ triQ₁ N b)
  let Q_b := (Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter Nat.Prime
  have hinj : Set.InjOn (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2, p.2))
      ((Base_b ×ˢ Q_b : Finset ((ℕ × ℕ) × ℕ)) : Set ((ℕ × ℕ) × ℕ)) := by
    rintro ⟨⟨a₁, a₂⟩, a₃⟩ _ ⟨⟨c₁, c₂⟩, c₃⟩ _ h
    dsimp at h
    rcases Prod.mk.injEq _ _ _ _ ▸ h with ⟨rfl, h23⟩
    rcases Prod.mk.injEq _ _ _ _ ▸ h23 with ⟨rfl, rfl⟩
    rfl
  have hcard_prod :
      ((triprimeBoxTriples z N b).filter (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card =
        ∑ pq ∈ Base_b,
          ((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
            (fun q₃ => Nat.Prime q₃ ∧ d ∣ (pq.1 * pq.2 * q₃ - 2))).card := by
    unfold triprimeBoxTriples
    change (((Base_b ×ˢ Q_b).image (fun p => (p.1.1, p.1.2, p.2))).filter _).card = _
    rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun pq _ => ?_
    dsimp [Q_b]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, Finset.filter_filter]
  rw [hcard_prod, Nat.cast_sum]
  -- Group `pq ∈ Base_b` by `l = pq.1 * pq.2 ∈ Ioc (triL₁ N b) (triL₂ N b)`:
  symm
  calc
    (∑ l ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
      triprimeSemiprimeCoeff z N b l *
        ((((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
          (fun q₃ => Nat.Prime q₃ ∧ d ∣ (l * q₃ - 2))).card : ℕ) : ℝ))
        = ∑ l ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
            ∑ pq ∈ Base_b.filter (fun pq => pq.1 * pq.2 = l),
              ((((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
                (fun q₃ => Nat.Prime q₃ ∧ d ∣ (pq.1 * pq.2 * q₃ - 2))).card : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          have hfilt_eq :
              Base_b.filter (fun pq => pq.1 * pq.2 = l) =
                (orderedTriprimeBasePairs z N).filter
                  (fun pq => pq.2 ≤ triQ₁ N b ∧ pq.1 * pq.2 = l) := by
            ext pq
            simp only [Base_b, Finset.mem_filter]
            constructor
            · rintro ⟨⟨hb_mem, _, hle⟩, hmul⟩; exact ⟨hb_mem, hle, hmul⟩
            · rintro ⟨hb_mem, hle, hmul⟩; exact ⟨⟨hb_mem, hmul ▸ hl, hle⟩, hmul⟩
          have hcongr_sum :
              (∑ pq ∈ Base_b.filter (fun pq => pq.1 * pq.2 = l),
                ((((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
                  (fun q₃ => Nat.Prime q₃ ∧ d ∣ (pq.1 * pq.2 * q₃ - 2))).card : ℕ) : ℝ)) =
              ∑ _pq ∈ Base_b.filter (fun pq => pq.1 * pq.2 = l),
                ((((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
                  (fun q₃ => Nat.Prime q₃ ∧ d ∣ (l * q₃ - 2))).card : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun pq hpq => ?_
            rw [(Finset.mem_filter.mp hpq).2]
          rw [hcongr_sum, Finset.sum_const, nsmul_eq_mul, hfilt_eq]
          rfl
    _ = ∑ pq ∈ Base_b,
          ((((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
            (fun q₃ => Nat.Prime q₃ ∧ d ∣ (pq.1 * pq.2 * q₃ - 2))).card : ℕ) : ℝ) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pq hpq => ?_
          have hmem_L : pq.1 * pq.2 ∈ Finset.Ioc (triL₁ N b) (triL₂ N b) :=
            (Finset.mem_filter.mp hpq).2.1
          rw [Finset.sum_eq_single (pq.1 * pq.2)]
          · simp
          · intro l _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hmem_L hnot

/-! ### Part 3: Unconditional `o(W)` Discharge of `triprimeUncoveredTriples` & Explicit Main + Well-Factorable Remainder Split -/

private lemma linear_1800_le_26_two_pow :
    ∀ m : ℕ, 14 ≤ m → 1800 * m + 100 ≤ 26 * (2 ^ m - 2) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have h2k : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hstep : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

private lemma eventually_fineSubdivExp_le_triQCutoffExp :
    ∀ᶠ N : ℕ in Filter.atTop,
      fineSubdivExp N ≤ triQCutoffExp N ∧ triQCutoffExp N ≤ triLCutoffExp N := by
  have hlog_top : Filter.Tendsto (fun N : ℕ => Nat.log 2 N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 ^ b, fun n hn => Nat.le_log_of_pow_le (by norm_num) hn⟩
  filter_upwards [hlog_top.eventually_ge_atTop 20000] with N hL
  have h2 : triQCutoffExp N ≤ triLCutoffExp N := by
    unfold triQCutoffExp triLCutoffExp; omega
  refine ⟨?_, h2⟩
  unfold fineSubdivExp fineSubdivUnitExp triQCutoffExp
  let L := Nat.log 2 N
  let u := Nat.log 2 (L + 2)
  have hu_ge : 14 ≤ u :=
    Nat.le_log_of_pow_le (by norm_num) (by dsimp [L]; omega : 2 ^ 14 ≤ L + 2)
  have hpow := linear_1800_le_26_two_pow u hu_ge
  have h2u_le : 2 ^ u ≤ L + 2 := Nat.pow_log_le_self 2 (by dsimp [L]; omega : L + 2 ≠ 0)
  dsimp [L, u] at hpow h2u_le
  omega

private lemma orderedTriprimeBasePairs_card_and_harm_bounds
    {z N : ℕ} (hz : 1 ≤ z) (hN16 : 16 ≤ N) (hlog2 : 2 < Real.log (N : ℝ)) :
    ((orderedTriprimeBasePairs z N).card : ℝ) ≤
      (4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) ∧
    (∑ pq ∈ orderedTriprimeBasePairs z N, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ)))) ≤
      4 * (Real.log (N : ℝ)) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN2_le : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
  have hlogN2 : 1 + Real.log ((N + 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h2N : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
    have hl2 := Real.log_le_log (by positivity) h2N
    rw [Real.log_mul two_ne_zero (ne_of_gt hN_pos)] at hl2
    linarith [log_two_le_three_div_four]
  have hharm := (harmonicSum_Icc_le_one_add_log (by omega : 1 ≤ N + 2)).trans hlogN2
  constructor
  · have hsub_prod :
        orderedTriprimeBasePairs z N ⊆
          (Finset.Icc 1 (N + 2)).biUnion fun q₁ =>
            (Finset.Icc 1 ((N + 2) / (z * q₁))).image (fun q₂ => (q₁, q₂)) := by
      rintro ⟨q₁, q₂⟩ hpq
      simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hpq
      rcases hpq with ⟨⟨⟨_, hq₁N⟩, ⟨hzq₂, _⟩⟩, hq₁_pr, hq₂_pr, _, hq₁q₂q₂⟩
      refine Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_Icc.mpr ⟨hq₁_pr.pos, hq₁N⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨q₂, Finset.mem_Icc.mpr ⟨hq₂_pr.pos, ?_⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hz hq₁_pr.pos)]
      calc q₂ * (z * q₁) = q₁ * q₂ * z := by ring
        _ ≤ q₁ * q₂ * q₂ := Nat.mul_le_mul_left (q₁ * q₂) hzq₂
        _ ≤ N + 2 := hq₁q₂q₂
    have hcard_le1 :
        ((orderedTriprimeBasePairs z N).card : ℝ) ≤
          ∑ q₁ ∈ Finset.Icc 1 (N + 2), (((N + 2) / (z * q₁) : ℕ) : ℝ) := by
      have h1 := (Finset.card_le_card hsub_prod).trans Finset.card_biUnion_le
      have h2 : (∑ q₁ ∈ Finset.Icc 1 (N + 2),
          ((Finset.Icc 1 ((N + 2) / (z * q₁))).image (fun q₂ => (q₁, q₂))).card) ≤
          ∑ q₁ ∈ Finset.Icc 1 (N + 2), ((N + 2) / (z * q₁)) :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
      exact_mod_cast (h1.trans h2)
    have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
    calc
      ((orderedTriprimeBasePairs z N).card : ℝ)
          ≤ ∑ q₁ ∈ Finset.Icc 1 (N + 2),
              (((N : ℝ) + 2) / (z : ℝ)) * (1 / (q₁ : ℝ)) := by
            refine hcard_le1.trans (Finset.sum_le_sum fun q₁ hq₁ => ?_)
            have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) :=
              Nat.cast_pos.mpr (Finset.mem_Icc.mp hq₁).1
            have hd_le := Nat.cast_div_le (m := N + 2) (n := z * q₁) (α := ℝ)
            push_cast at hd_le
            calc (((N + 2) / (z * q₁) : ℕ) : ℝ)
                ≤ ((N : ℝ) + 2) / ((z : ℝ) * (q₁ : ℝ)) := hd_le
              _ = (((N : ℝ) + 2) / (z : ℝ)) * (1 / (q₁ : ℝ)) := by
                    field_simp [ne_of_gt hz_pos, ne_of_gt hq₁_pos]
      _ = (((N : ℝ) + 2) / (z : ℝ)) * ∑ q₁ ∈ Finset.Icc 1 (N + 2), (1 / (q₁ : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 * (N : ℝ)) / (z : ℝ)) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hN2_le hz_pos.le) hharm
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) := by ring
  · have hsub_sq :
        orderedTriprimeBasePairs z N ⊆ Finset.Icc 1 (N + 2) ×ˢ Finset.Icc 1 (N + 2) := by
      rintro ⟨q₁, q₂⟩ hpq
      simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hpq ⊢
      exact ⟨⟨hpq.2.1.pos, hpq.1.1.2⟩, ⟨hpq.2.2.1.pos, hpq.1.2.2⟩⟩
    calc
      (∑ pq ∈ orderedTriprimeBasePairs z N, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))))
          ≤ ∑ pq ∈ Finset.Icc 1 (N + 2) ×ˢ Finset.Icc 1 (N + 2),
              (1 / (pq.1 : ℝ)) * (1 / (pq.2 : ℝ)) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_sq fun _ _ _ => by positivity).trans_eq ?_
            exact Finset.sum_congr rfl fun _ _ => by rw [one_div_mul_one_div]
      _ = (∑ q₁ ∈ Finset.Icc 1 (N + 2), (1 / (q₁ : ℝ))) *
            (∑ q₂ ∈ Finset.Icc 1 (N + 2), (1 / (q₂ : ℝ))) := by
            rw [Finset.sum_product]
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
      _ ≤ (2 * Real.log (N : ℝ)) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul hharm hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 4 * (Real.log (N : ℝ)) ^ 2 := by ring

private def triprimeBadSlice (N : ℕ) (pq : ℕ × ℕ) : Finset ℕ :=
  let M := fineSubdivStep N
  Finset.Icc pq.2 ((pq.2 * (M + 1)) / M) ∪
    Finset.Ioc (((N + 2) * M ^ 2) / ((M + 1) ^ 2 * (pq.1 * pq.2)))
      ((N + 2) / (pq.1 * pq.2))

private lemma triprimeUncoveredTriples_subset_badSlice
    {z N : ℕ} (hz_ge8 : 8 ≤ z)
    (hr_le_Q : fineSubdivExp N ≤ triQCutoffExp N)
    (hQ_le_L : triQCutoffExp N ≤ triLCutoffExp N)
    (h2Q_lt_z : 2 ^ triQCutoffExp N < z)
    (h2L_lt_zz : 2 ^ triLCutoffExp N < z * z) :
    triprimeUncoveredTriples z z N ⊆
      (orderedTriprimeBasePairs z N).biUnion
        (fun pq => (triprimeBadSlice N pq).image (fun q₃ => (pq.1, pq.2, q₃))) := by
  let M := fineSubdivStep N
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  intro t ht
  unfold triprimeUncoveredTriples at ht
  rcases Finset.mem_sdiff.mp ht with ⟨ht_ord, ht_not_cov⟩
  unfold orderedTriprimeTriples at ht_ord
  rcases Finset.mem_biUnion.mp ht_ord with ⟨⟨q₁, q₂⟩, hpq_base, hq₃_img⟩
  rcases Finset.mem_image.mp hq₃_img with ⟨q₃, hq₃_f, rfl⟩
  rcases Finset.mem_filter.mp hq₃_f with ⟨hq₃_Icc, hq₃_pr, _⟩
  rcases Finset.mem_Icc.mp hq₃_Icc with ⟨hq₂₃, hq₃_div⟩
  have hpq_f := hpq_base
  simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at hpq_f
  rcases hpq_f with ⟨⟨⟨hzq₁, _⟩, ⟨hzq₂, _⟩⟩, hq₁_pr, hq₂_pr, _, _⟩
  have hprod_le : q₁ * q₂ * q₃ ≤ N + 2 := by
    have hm := (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos)).mp hq₃_div
    rwa [mul_comm] at hm
  have hl_le : q₁ * q₂ ≤ N + 2 := by
    have : q₁ * q₂ * 1 ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left _ hq₃_pr.pos
    omega
  have hq₃_le : q₃ ≤ N + 2 := by
    have : 1 * q₃ ≤ (q₁ * q₂) * q₃ :=
      Nat.mul_le_mul_right q₃ (Nat.mul_pos hq₁_pr.pos hq₂_pr.pos)
    omega
  have hl_gt : 2 ^ triLCutoffExp N < q₁ * q₂ :=
    lt_of_lt_of_le h2L_lt_zz (Nat.mul_le_mul hzq₁ hzq₂)
  have hq₃_gt : 2 ^ triQCutoffExp N < q₃ :=
    lt_of_lt_of_le h2Q_lt_z (hzq₂.trans hq₂₃)
  rcases mem_dyadSub_of_gt_two_pow (hr_le_Q.trans hQ_le_L) hl_gt hl_le with
    ⟨hℓ_l, hi_l, _, hIoc_l⟩
  rcases mem_dyadSub_of_gt_two_pow hr_le_Q hq₃_gt hq₃_le with
    ⟨hℓ_q, hi_q, _, hIoc_q⟩
  set ℓ_l := Nat.log 2 (q₁ * q₂ - 1)
  set i_l := ((q₁ * q₂ - 1) - 2 ^ ℓ_l) / 2 ^ (ℓ_l - fineSubdivExp N)
  set ℓ_q := Nat.log 2 (q₃ - 1)
  set i_q := ((q₃ - 1) - 2 ^ ℓ_q) / 2 ^ (ℓ_q - fineSubdivExp N)
  let b := encodeBoxIdx ℓ_l i_l ℓ_q i_q
  have hL₁_eq : triL₁ N b = dyadSubLo (fineSubdivExp N) ℓ_l i_l := by unfold triL₁; simp [b]
  have hL₂_eq : triL₂ N b = dyadSubHi (fineSubdivExp N) ℓ_l i_l := by unfold triL₂; simp [b]
  have hQ₁_eq : triQ₁ N b = dyadSubLo (fineSubdivExp N) ℓ_q i_q := by unfold triQ₁; simp [b]
  have hQ₂_eq : triQ₂ N b = dyadSubHi (fineSubdivExp N) ℓ_q i_q := by unfold triQ₂; simp [b]
  have hr_l : fineSubdivExp N ≤ ℓ_l :=
    (hr_le_Q.trans hQ_le_L).trans (Finset.mem_Icc.mp hℓ_l).1
  have hr_q : fineSubdivExp N ≤ ℓ_q :=
    hr_le_Q.trans (Finset.mem_Icc.mp hℓ_q).1
  have hlow_ok : z + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) := by
    have h2L₁ : q₁ * q₂ ≤ 2 * triL₁ N b := by
      rw [hL₁_eq]
      have hhi : q₁ * q₂ ≤ dyadSubHi (fineSubdivExp N) ℓ_l i_l := (Finset.mem_Ioc.mp hIoc_l).2
      have h2p : dyadSubHi (fineSubdivExp N) ℓ_l i_l ≤ 2 ^ (ℓ_l + 1) :=
        dyadSubHi_le_two_pow_succ hr_l hi_l
      unfold dyadSubLo
      have : 2 ^ (ℓ_l + 1) = 2 * 2 ^ ℓ_l := by ring
      omega
    have hQ₁_ge1 : 1 ≤ triQ₁ N b := by rw [hQ₁_eq]; exact one_le_dyadSubLo _ _ _
    have hzz1 : 8 * z ≤ z * z := Nat.mul_le_mul_right z hz_ge8
    have hzz2 : z * z ≤ q₁ * q₂ := Nat.mul_le_mul hzq₁ hzq₂
    have h4z : 4 * (z + 2) ≤ q₁ * q₂ := by omega
    have h2L₁' : 2 * (z + 2) ≤ triL₁ N b + 1 := by omega
    have hmul1 : (triL₁ N b + 1) * 1 ≤ (triL₁ N b + 1) * (triQ₁ N b + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  refine Finset.mem_biUnion.mpr ⟨(q₁, q₂), hpq_base, Finset.mem_image.mpr ⟨q₃, ?_, rfl⟩⟩
  unfold triprimeBadSlice
  rw [Finset.mem_union]
  by_cases hq₂_le_Q₁ : q₂ ≤ triQ₁ N b
  · right
    have hnot_hi : ¬ (triL₂ N b * triQ₂ N b ≤ N + 2) := by
      intro hhi_ok
      apply ht_not_cov
      refine Finset.mem_biUnion.mpr ⟨b, ?_, ?_⟩
      · unfold triprimeDecoupledBoxes
        refine Finset.mem_filter.mpr ⟨?_, hlow_ok, hhi_ok⟩
        refine Finset.mem_image.mpr ⟨((ℓ_l, i_l), (ℓ_q, i_q)), ?_, rfl⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hℓ_l, Finset.mem_range.mpr hi_l⟩,
            Finset.mem_product.mpr ⟨hℓ_q, Finset.mem_range.mpr hi_q⟩⟩
      · unfold triprimeBoxTriples
        refine Finset.mem_image.mpr ⟨((q₁, q₂), q₃), ?_, rfl⟩
        refine Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hpq_base, by rwa [hL₁_eq, hL₂_eq], hq₂_le_Q₁⟩,
            Finset.mem_filter.mpr ⟨by rwa [hQ₁_eq, hQ₂_eq], hq₃_pr⟩⟩
    have hgt_N2 : N + 2 < triL₂ N b * triQ₂ N b := by omega
    have hL_rat : triL₂ N b * M ≤ triL₁ N b * (M + 1) := by
      rw [hL₁_eq, hL₂_eq]; exact dyadSubHi_mul_two_pow_le hr_l
    have hQ_rat : triQ₂ N b * M ≤ triQ₁ N b * (M + 1) := by
      rw [hQ₁_eq, hQ₂_eq]; exact dyadSubHi_mul_two_pow_le hr_q
    have hL₁_lt : triL₁ N b < q₁ * q₂ := by rw [hL₁_eq]; exact (Finset.mem_Ioc.mp hIoc_l).1
    have hQ₁_lt : triQ₁ N b < q₃ := by rw [hQ₁_eq]; exact (Finset.mem_Ioc.mp hIoc_q).1
    have hmul_M2 :
        (N + 2) * M ^ 2 < ((M + 1) ^ 2 * (q₁ * q₂)) * q₃ := by
      calc (N + 2) * M ^ 2
          < (triL₂ N b * triQ₂ N b) * M ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hgt_N2 (pow_pos hM_pos 2)
        _ = (triL₂ N b * M) * (triQ₂ N b * M) := by ring
        _ ≤ (triL₁ N b * (M + 1)) * (triQ₁ N b * (M + 1)) := Nat.mul_le_mul hL_rat hQ_rat
        _ = (triL₁ N b * triQ₁ N b) * (M + 1) ^ 2 := by ring
        _ ≤ ((q₁ * q₂) * q₃) * (M + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hL₁_lt.le hQ₁_lt.le)
        _ = ((M + 1) ^ 2 * (q₁ * q₂)) * q₃ := by ring
    exact Finset.mem_Ioc.mpr ⟨Nat.div_lt_of_lt_mul hmul_M2, hq₃_div⟩
  · left
    have hQ₁_lt_q₂ : triQ₁ N b < q₂ := by omega
    have hq₃_le_Q₂ : q₃ ≤ triQ₂ N b := by rw [hQ₂_eq]; exact (Finset.mem_Ioc.mp hIoc_q).2
    have hQ_rat : triQ₂ N b * M ≤ triQ₁ N b * (M + 1) := by
      rw [hQ₁_eq, hQ₂_eq]; exact dyadSubHi_mul_two_pow_le hr_q
    have hmul_le : q₃ * M ≤ q₂ * (M + 1) := by
      calc q₃ * M ≤ triQ₂ N b * M := Nat.mul_le_mul_right M hq₃_le_Q₂
        _ ≤ triQ₁ N b * (M + 1) := hQ_rat
        _ ≤ q₂ * (M + 1) := Nat.mul_le_mul_right (M + 1) hQ₁_lt_q₂.le
    exact Finset.mem_Icc.mpr ⟨hq₂₃, (Nat.le_div_iff_mul_le hM_pos).mpr hmul_le⟩

private lemma triprimeBadSlice_card_le
    {z N : ℕ} {pq : ℕ × ℕ} (hpq : pq ∈ orderedTriprimeBasePairs z N) :
    ((triprimeBadSlice N pq).card : ℝ) ≤
      2 + ((4 * (N : ℝ) + 8) / (fineSubdivStep N : ℝ)) * (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) := by
  let M := fineSubdivStep N
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  rcases pq with ⟨q₁, q₂⟩
  simp only [orderedTriprimeBasePairs, Finset.mem_filter] at hpq
  rcases hpq with ⟨_, hq₁_pr, hq₂_pr, _, hq₁q₂q₂⟩
  have hprod_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁_pr.pos hq₂_pr.pos
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hq₁q₂_pos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hq₁_pr.pos) (Nat.cast_pos.mpr hq₂_pr.pos)
  have hcard_u : (triprimeBadSlice N (q₁, q₂)).card ≤
      (Finset.Icc q₂ ((q₂ * (M + 1)) / M)).card +
        (Finset.Ioc (((N + 2) * M ^ 2) / ((M + 1) ^ 2 * (q₁ * q₂)))
          ((N + 2) / (q₁ * q₂))).card :=
    Finset.card_union_le _ _
  have hc1 : ((Finset.Icc q₂ ((q₂ * (M + 1)) / M)).card : ℝ) ≤
      1 + ((N : ℝ) + 2) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) := by
    rw [Nat.card_Icc]
    have hdiv_eq : (q₂ * (M + 1)) / M + 1 - q₂ = q₂ / M + 1 := by
      have h1 : q₂ * (M + 1) = q₂ + q₂ * M := by ring
      rw [h1, Nat.add_mul_div_right _ _ hM_pos]
      have h2 : q₂ / M + q₂ + 1 = (q₂ / M + 1) + q₂ := by ring
      rw [h2, Nat.add_sub_cancel]
    have hq₂_le_quot : (q₂ : ℝ) ≤ ((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      rw [le_div_iff₀ hq₁q₂_pos]
      have hcast_prod : ((q₁ * q₂ * q₂ : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hq₁q₂q₂
      push_cast at hcast_prod
      linarith only [hcast_prod]
    have hcast1 : (((q₂ * (M + 1)) / M + 1 - q₂ : ℕ) : ℝ) ≤ (q₂ : ℝ) / (M : ℝ) + 1 := by
      rw [hdiv_eq]
      push_cast
      have hd := Nat.cast_div_le (m := q₂) (n := M) (α := ℝ)
      linarith only [hd]
    have hdiv_le : (q₂ : ℝ) / (M : ℝ) ≤
        ((N : ℝ) + 2) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) := by
      calc (q₂ : ℝ) / (M : ℝ)
          ≤ (((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ))) / (M : ℝ) :=
            div_le_div_of_nonneg_right hq₂_le_quot hM_r_pos.le
        _ = ((N : ℝ) + 2) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) := by
            rw [div_div, mul_comm ((q₁ : ℝ) * (q₂ : ℝ)) (M : ℝ)]
    linarith only [hcast1, hdiv_le]
  have hc2 :
      ((Finset.Ioc (((N + 2) * M ^ 2) / ((M + 1) ^ 2 * (q₁ * q₂)))
        ((N + 2) / (q₁ * q₂))).card : ℝ) ≤
        1 + (3 * ((N : ℝ) + 2)) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) := by
    rw [Nat.card_Ioc]
    let Num := (N + 2) * M ^ 2
    let Den := (M + 1) ^ 2 * (q₁ * q₂)
    have hDen_pos_nat : 0 < Den := Nat.mul_pos (pow_pos (Nat.succ_pos M) 2) hprod_pos
    have hDen_pos : (0 : ℝ) < (Den : ℝ) := Nat.cast_pos.mpr hDen_pos_nat
    let A_num := (N + 2) / (q₁ * q₂)
    let B_num := Num / Den
    have hA_hi : (A_num : ℝ) ≤ ((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      dsimp [A_num]
      simpa using (Nat.cast_div_le (m := N + 2) (n := q₁ * q₂) (α := ℝ))
    have hB_lo :
        (((N : ℝ) + 2) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ))) - 1 ≤
          (B_num : ℝ) := by
      have hdiv_lt : Num < Den * (B_num + 1) := by
        dsimp [B_num]
        have hd := Nat.div_add_mod Num Den
        have hm := Nat.mod_lt Num hDen_pos_nat
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hcast_lt : (Num : ℝ) < (Den : ℝ) * ((B_num : ℝ) + 1) := by exact_mod_cast hdiv_lt
      have hdiv_r : (Num : ℝ) / (Den : ℝ) < (B_num : ℝ) + 1 :=
        (div_lt_iff₀ hDen_pos).mpr (by rwa [mul_comm])
      have hNum_r : (Num : ℝ) = ((N : ℝ) + 2) * (M : ℝ) ^ 2 := by dsimp [Num]; push_cast; ring
      have hDen_r : (Den : ℝ) = ((M : ℝ) + 1) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ)) := by
        dsimp [Den]; push_cast; ring
      rw [hNum_r, hDen_r] at hdiv_r
      linarith only [hdiv_r]
    have hsub_cast : ((A_num - B_num : ℕ) : ℝ) ≤
        max 0 ((A_num : ℝ) - (B_num : ℝ)) := by
      by_cases hle : B_num ≤ A_num
      · rw [Nat.cast_sub hle]; exact le_max_right _ _
      · have hz0 : A_num - B_num = 0 := by omega
        rw [hz0]; simp
    have hdiff_r :
        (A_num : ℝ) - (B_num : ℝ) ≤
          1 + (3 * ((N : ℝ) + 2)) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) := by
      have hM1_pos : (0 : ℝ) < ((M : ℝ) + 1) ^ 2 := by positivity
      have hrat :
          ((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ)) -
            (((N : ℝ) + 2) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ))) ≤
            (3 * ((N : ℝ) + 2)) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) := by
        have h1 : (1 : ℝ) - (M : ℝ) ^ 2 / ((M : ℝ) + 1) ^ 2 =
            (2 * (M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2 := by
          field_simp [ne_of_gt hM1_pos]; ring
        have h2 : (2 * (M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2 ≤ 3 / (M : ℝ) := by
          rw [div_le_div_iff₀ hM1_pos hM_r_pos]
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
          nlinarith only [hM1]
        have hfac :
            ((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ)) -
              (((N : ℝ) + 2) * (M : ℝ) ^ 2) / (((M : ℝ) + 1) ^ 2 * ((q₁ : ℝ) * (q₂ : ℝ))) =
            (((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ))) *
              (1 - (M : ℝ) ^ 2 / ((M : ℝ) + 1) ^ 2) := by
          field_simp [ne_of_gt hq₁q₂_pos, ne_of_gt hM1_pos]
        rw [hfac, h1]
        calc
          (((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ))) *
              ((2 * (M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2)
              ≤ (((N : ℝ) + 2) / ((q₁ : ℝ) * (q₂ : ℝ))) * (3 / (M : ℝ)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (3 * ((N : ℝ) + 2)) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ))) := by
                field_simp [ne_of_gt hq₁q₂_pos, ne_of_gt hM_r_pos]
      linarith only [hA_hi, hB_lo, hrat]
    exact hsub_cast.trans (max_le (by positivity) hdiff_r)
  have hcast_u : ((triprimeBadSlice N (q₁, q₂)).card : ℝ) ≤
      ((Finset.Icc q₂ ((q₂ * (M + 1)) / M)).card : ℝ) +
        ((Finset.Ioc (((N + 2) * M ^ 2) / ((M + 1) ^ 2 * (q₁ * q₂)))
          ((N + 2) / (q₁ * q₂))).card : ℝ) := by
    exact_mod_cast hcard_u
  have hcomb :
      (1 + ((N : ℝ) + 2) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)))) +
        (1 + (3 * ((N : ℝ) + 2)) / ((M : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)))) =
      2 + ((4 * (N : ℝ) + 8) / (M : ℝ)) * (1 / ((q₁ : ℝ) * (q₂ : ℝ))) := by
    field_simp [ne_of_gt hM_r_pos, ne_of_gt hq₁q₂_pos]; ring
  dsimp [M] at hc1 hc2 hcast_u hcomb ⊢
  linarith only [hcast_u, hc1, hc2, hcomb]

private lemma triprimeUncoveredTriples_card_le_explicit
    {z N : ℕ} {C₃ : ℝ} (hN16 : 16 ≤ N) (hz_ge8 : 8 ≤ z) (hlog2 : 2 < Real.log (N : ℝ))
    (hC₃ : (3 : ℝ) ^ 18 ≤ C₃)
    (hr_le_Q : fineSubdivExp N ≤ triQCutoffExp N)
    (hQ_le_L : triQCutoffExp N ≤ triLCutoffExp N)
    (h2Q_lt_z : 2 ^ triQCutoffExp N < z)
    (h2L_lt_zz : 2 ^ triLCutoffExp N < z * z) :
    ((triprimeUncoveredTriples z z N).card : ℝ) ≤
      (8 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) +
        (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) := by
  let M := fineSubdivStep N
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  have hunc_sub := triprimeUncoveredTriples_subset_badSlice hz_ge8 hr_le_Q hQ_le_L h2Q_lt_z h2L_lt_zz
  rcases orderedTriprimeBasePairs_card_and_harm_bounds (by omega : 1 ≤ z) hN16 hlog2 with
    ⟨hbase_card, hharm_sq⟩
  have h1 : (triprimeUncoveredTriples z z N).card ≤
      ∑ pq ∈ orderedTriprimeBasePairs z N, (triprimeBadSlice N pq).card := by
    refine (Finset.card_le_card hunc_sub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have h1r : ((triprimeUncoveredTriples z z N).card : ℝ) ≤
      ∑ pq ∈ orderedTriprimeBasePairs z N, ((triprimeBadSlice N pq).card : ℝ) := by
    exact_mod_cast h1
  have h2 :
      (∑ pq ∈ orderedTriprimeBasePairs z N, ((triprimeBadSlice N pq).card : ℝ)) ≤
        2 * ((orderedTriprimeBasePairs z N).card : ℝ) +
          ((4 * (N : ℝ) + 8) / (M : ℝ)) *
            ∑ pq ∈ orderedTriprimeBasePairs z N, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) := by
    calc
      (∑ pq ∈ orderedTriprimeBasePairs z N, ((triprimeBadSlice N pq).card : ℝ))
          ≤ ∑ pq ∈ orderedTriprimeBasePairs z N,
              (2 + ((4 * (N : ℝ) + 8) / (M : ℝ)) * (1 / ((pq.1 : ℝ) * (pq.2 : ℝ)))) :=
            Finset.sum_le_sum fun _ hpq => triprimeBadSlice_card_le hpq
      _ = 2 * ((orderedTriprimeBasePairs z N).card : ℝ) +
            ((4 * (N : ℝ) + 8) / (M : ℝ)) *
              ∑ pq ∈ orderedTriprimeBasePairs z N, (1 / ((pq.1 : ℝ) * (pq.2 : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [mul_comm (2 : ℝ)]
  rcases fineSubdivStep_bounds (by omega : 2 ≤ N) with ⟨_, hM_lo⟩
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_two hlog2
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have h4N8 : 4 * (N : ℝ) + 8 ≤ 16 * (N : ℝ) := by linarith only [hN16_r]
  have hC₃_nn : 0 ≤ C₃ := le_trans (pow_nonneg zero_le_three 18) hC₃
  have hlog18_lo : (Real.log (N : ℝ)) ^ 18 ≤ C₃ * (M : ℝ) := by
    have hle1 : (Real.log (N : ℝ)) ^ 18 ≤ (1 + Real.log (N : ℝ)) ^ 18 :=
      pow_le_pow_left₀ hlog_pos.le (by linarith only [hlog_pos]) 18
    exact (hle1.trans hM_lo).trans (mul_le_mul_of_nonneg_right hC₃ hM_r_pos.le)
  have hdivM :
      ((4 * (N : ℝ) + 8) / (M : ℝ)) * (4 * (Real.log (N : ℝ)) ^ 2) ≤
        (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) := by
    have hlog16_pos : (0 : ℝ) < (Real.log (N : ℝ)) ^ 16 := pow_pos hlog_pos 16
    have hrew_r :
        (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) =
          (64 * C₃ * (N : ℝ)) / (Real.log (N : ℝ)) ^ 16 := by ring
    have hrew_l :
        ((4 * (N : ℝ) + 8) / (M : ℝ)) * (4 * (Real.log (N : ℝ)) ^ 2) =
          ((4 * (N : ℝ) + 8) * 4 * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) := by ring
    rw [hrew_l, hrew_r, div_le_div_iff₀ hM_r_pos hlog16_pos]
    have hpow18 : (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 16 =
        (Real.log (N : ℝ)) ^ 18 := by rw [← pow_add]
    calc
      ((4 * (N : ℝ) + 8) * 4 * (Real.log (N : ℝ)) ^ 2) * (Real.log (N : ℝ)) ^ 16
          = ((4 * (N : ℝ) + 8) * 4) * ((Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 16) := by ring
      _ ≤ (16 * (N : ℝ) * 4) * (C₃ * (M : ℝ)) := by
            rw [hpow18]
            exact mul_le_mul (by linarith only [h4N8]) hlog18_lo
              (pow_nonneg hlog_pos.le 18) (by positivity)
      _ = 64 * C₃ * (N : ℝ) * (M : ℝ) := by ring
  calc
    ((triprimeUncoveredTriples z z N).card : ℝ)
        ≤ 2 * ((orderedTriprimeBasePairs z N).card : ℝ) +
            ((4 * (N : ℝ) + 8) / (M : ℝ)) * (4 * (Real.log (N : ℝ)) ^ 2) :=
          h1r.trans (h2.trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hharm_sq (by positivity))))
    _ ≤ 2 * ((4 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ)) +
          (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) :=
          add_le_add (mul_le_mul_of_nonneg_left hbase_card zero_le_two) hdivM
    _ = (8 * (N : ℝ) / (z : ℝ)) * Real.log (N : ℝ) +
          (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) := by ring

private lemma eventually_triprimeUncovered_abstract
    {C₂ C₃ ε₀ : ℝ} (hC₂ : 0 < C₂) (hC₃ : (3 : ℝ) ^ 18 ≤ C₃) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((triprimeUncoveredTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) <
        ε₀ * twinSieveScale C₂ N := by
  let zfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  have hr3 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (3 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 100)).comp tendsto_natCast_atTop_atTop
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC₃_nn : 0 ≤ C₃ := le_trans (pow_nonneg zero_le_three 18) hC₃
  filter_upwards [Filter.eventually_ge_atTop 16,
    eventually_fineSubdivExp_le_triQCutoffExp,
    hr1.eventually_gt_atTop 4,
    hr3.eventually_gt_atTop ((32 * (13 : ℝ) ^ 3) / (C₂ * ε₀)),
    hr27.eventually_gt_atTop 16,
    hlog_top.eventually_gt_atTop (max 2 ((64 * C₃ + 1) / (C₂ * ε₀)))]
    with N hN16 ⟨hr_le_Q, hQ_le_L⟩ hr1_gt hr3_gt hr27_gt hlog_gt
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog2 : 2 < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlog_gt
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_two hlog2
  have h2Q_lt_z : 2 ^ triQCutoffExp N < zfn N := by
    have hpow_le : ((2 ^ triQCutoffExp N : ℕ) : ℝ) ≤ (N : ℝ) ^ (26 / 100 : ℝ) := by
      have h2L : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
      have hlog_2Q : Real.log ((2 ^ triQCutoffExp N : ℕ) : ℝ) ≤
          (26 / 100 : ℝ) * Real.log (N : ℝ) := by
        push_cast
        rw [Real.log_pow]
        have hdiv : (triQCutoffExp N : ℝ) ≤ (26 / 100 : ℝ) * (Nat.log 2 N : ℝ) := by
          unfold triQCutoffExp
          have h1 : ((26 * Nat.log 2 N) / 100 : ℕ) * 100 ≤ 26 * Nat.log 2 N :=
            Nat.div_mul_le_self _ 100
          have h1r : (((26 * Nat.log 2 N) / 100 : ℕ) : ℝ) * 100 ≤ 26 * (Nat.log 2 N : ℝ) := by
            exact_mod_cast h1
          linarith only [h1r]
        have h2L_log : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
          have := Real.log_le_log (by positivity) h2L
          rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
        have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        nlinarith only [hdiv, h2L_log, hl2p]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < ((2 ^ triQCutoffExp N : ℕ) : ℝ)),
        Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ))]
      exact Real.exp_le_exp.mpr hlog_2Q
    have hz_gt : (2 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) < (zfn N : ℝ) := by
      have hfl : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (zfn N : ℝ) := Nat.sub_one_lt_floor _
      have hsplit : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have h26_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (26 / 100 : ℝ) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hN1) (by norm_num)
      nlinarith only [hfl, hsplit, h26_ge1, hr1_gt]
    have hlt_r : ((2 ^ triQCutoffExp N : ℕ) : ℝ) < (zfn N : ℝ) := by
      have h26_nn : (0 : ℝ) ≤ (N : ℝ) ^ (26 / 100 : ℝ) := Real.rpow_nonneg hN_pos.le _
      linarith only [hpow_le, hz_gt, h26_nn]
    exact_mod_cast hlt_r
  have h2L_lt_zz : 2 ^ triLCutoffExp N < zfn N * zfn N := by
    have hpow_le : ((2 ^ triLCutoffExp N : ℕ) : ℝ) ≤ (N : ℝ) ^ (52 / 100 : ℝ) := by
      have h2L : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
      have hlog_2L : Real.log ((2 ^ triLCutoffExp N : ℕ) : ℝ) ≤
          (52 / 100 : ℝ) * Real.log (N : ℝ) := by
        push_cast
        rw [Real.log_pow]
        have hdiv : (triLCutoffExp N : ℝ) ≤ (52 / 100 : ℝ) * (Nat.log 2 N : ℝ) := by
          unfold triLCutoffExp
          have h1 : ((52 * Nat.log 2 N) / 100 : ℕ) * 100 ≤ 52 * Nat.log 2 N :=
            Nat.div_mul_le_self _ 100
          have h1r : (((52 * Nat.log 2 N) / 100 : ℕ) : ℝ) * 100 ≤ 52 * (Nat.log 2 N : ℝ) := by
            exact_mod_cast h1
          linarith only [h1r]
        have h2L_log : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
          have := Real.log_le_log (by positivity) h2L
          rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
        have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        nlinarith only [hdiv, h2L_log, hl2p]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < ((2 ^ triLCutoffExp N : ℕ) : ℝ)),
        Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ))]
      exact Real.exp_le_exp.mpr hlog_2L
    have hz_lo : (2 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) < (zfn N : ℝ) := by
      have hfl : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (zfn N : ℝ) := Nat.sub_one_lt_floor _
      have hsplit : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have h26_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (26 / 100 : ℝ) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hN1) (by norm_num)
      nlinarith only [hfl, hsplit, h26_ge1, hr1_gt]
    have hzz_gt : (N : ℝ) ^ (52 / 100 : ℝ) < ((zfn N * zfn N : ℕ) : ℝ) := by
      push_cast
      have hsq52 : (N : ℝ) ^ (52 / 100 : ℝ) =
          (N : ℝ) ^ (26 / 100 : ℝ) * (N : ℝ) ^ (26 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have h26_pos : (0 : ℝ) < (N : ℝ) ^ (26 / 100 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      nlinarith only [hz_lo, hsq52, h26_pos]
    exact_mod_cast hpow_le.trans_lt hzz_gt
  have hz_ge8 : 8 ≤ zfn N := Nat.le_floor (by linarith only [hr27_gt])
  have htot_unc := triprimeUncoveredTriples_card_le_explicit
    hN16 hz_ge8 hlog2 hC₃ hr_le_Q hQ_le_L h2Q_lt_z h2L_lt_zz
  have hpart1_lt :
      (8 * (N : ℝ) / (zfn N : ℝ)) * Real.log (N : ℝ) <
        (ε₀ / 2) * twinSieveScale C₂ N := by
    unfold twinSieveScale
    have hlog_rpow8 : Real.log (N : ℝ) ≤ (100 / 8 : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ) := by
      have hexp := Real.add_one_le_exp (Real.log ((N : ℝ) ^ (8 / 100 : ℝ)))
      rw [Real.exp_log (Real.rpow_pos_of_pos hN_pos _), Real.log_rpow hN_pos] at hexp
      linarith only [hexp]
    have hlog3_le : (Real.log (N : ℝ)) ^ 3 ≤ (13 : ℝ) ^ 3 * (N : ℝ) ^ (24 / 100 : ℝ) := by
      have h13 : Real.log (N : ℝ) ≤ 13 * (N : ℝ) ^ (8 / 100 : ℝ) := by
        have h8_nn : (0 : ℝ) ≤ (N : ℝ) ^ (8 / 100 : ℝ) := Real.rpow_nonneg hN_pos.le _
        linarith only [hlog_rpow8, h8_nn]
      calc
        (Real.log (N : ℝ)) ^ 3
            ≤ (13 * (N : ℝ) ^ (8 / 100 : ℝ)) ^ 3 :=
              pow_le_pow_left₀ hlog_pos.le h13 3
        _ = (13 : ℝ) ^ 3 * ((N : ℝ) ^ (8 / 100 : ℝ)) ^ (3 : ℕ) := by ring
        _ = (13 : ℝ) ^ 3 * (N : ℝ) ^ (24 / 100 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (8 / 100 : ℝ)) 3, ← Real.rpow_mul hN_pos.le]
              norm_num
    have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (zfn N : ℝ) := by
      have hfl : (N : ℝ) ^ (27 / 100 : ℝ) - 1 < (zfn N : ℝ) := Nat.sub_one_lt_floor _
      linarith only [hfl, hr27_gt]
    have hz_pos : (0 : ℝ) < (zfn N : ℝ) := by positivity
    have hmul_z : 16 * (Real.log (N : ℝ)) ^ 3 < C₂ * ε₀ * (zfn N : ℝ) := by
      have hCε_N3 : 32 * (13 : ℝ) ^ 3 < C₂ * ε₀ * (N : ℝ) ^ (3 / 100 : ℝ) := by
        have h1 := (div_lt_iff₀ (by positivity : 0 < C₂ * ε₀)).mp hr3_gt
        linarith only [h1]
      have h27_split : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (3 / 100 : ℝ) * (N : ℝ) ^ (24 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      calc
        16 * (Real.log (N : ℝ)) ^ 3
            ≤ 16 * ((13 : ℝ) ^ 3 * (N : ℝ) ^ (24 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog3_le (by norm_num)
        _ = (1 / 2 : ℝ) * (32 * (13 : ℝ) ^ 3) * (N : ℝ) ^ (24 / 100 : ℝ) := by ring
        _ < (1 / 2 : ℝ) * (C₂ * ε₀ * (N : ℝ) ^ (3 / 100 : ℝ)) * (N : ℝ) ^ (24 / 100 : ℝ) :=
              mul_lt_mul_of_pos_right
                (mul_lt_mul_of_pos_left hCε_N3 (by norm_num))
                (Real.rpow_pos_of_pos hN_pos _)
        _ = C₂ * ε₀ * ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) := by rw [h27_split]; ring
        _ ≤ C₂ * ε₀ * (zfn N : ℝ) := mul_le_mul_of_nonneg_left hz_lo (by positivity)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hz_pos]
    have hlog2_pos : (0 : ℝ) < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
    have hrew_r :
        (ε₀ / 2) * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (zfn N : ℝ) =
          (C₂ * ε₀ * (zfn N : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ 2 := by
      field_simp [ne_of_gt hlog2_pos]
    rw [hrew_r, lt_div_iff₀ hlog2_pos]
    have h8_lt : 8 * (Real.log (N : ℝ)) ^ 3 < C₂ * ε₀ * (zfn N : ℝ) := by
      have hl3_nn : 0 ≤ (Real.log (N : ℝ)) ^ 3 := pow_nonneg hlog_pos.le 3
      linarith only [hmul_z, hl3_nn]
    calc
      8 * (N : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2
          = (8 * (Real.log (N : ℝ)) ^ 3) * (N : ℝ) := by ring
      _ < (C₂ * ε₀ * (zfn N : ℝ)) * (N : ℝ) :=
            mul_lt_mul_of_pos_right h8_lt hN_pos
      _ = C₂ * ε₀ * (zfn N : ℝ) * (N : ℝ) := by ring
  have hpart2_lt :
      (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) <
        (ε₀ / 2) * twinSieveScale C₂ N := by
    unfold twinSieveScale
    have hK_lt : 64 * C₃ < C₂ * ε₀ * Real.log (N : ℝ) := by
      have h1 := (div_lt_iff₀ (by positivity : 0 < C₂ * ε₀)).mp
        ((le_max_right _ _).trans_lt hlog_gt)
      linarith only [h1]
    have hlog13_ge1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 13 :=
      one_le_pow₀ (by linarith only [hlog2] : (1 : ℝ) ≤ Real.log (N : ℝ))
    have hlog_le14 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 14 := by
      calc Real.log (N : ℝ) = Real.log (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 13 :=
              mul_le_mul_of_nonneg_left hlog13_ge1 hlog_pos.le
        _ = (Real.log (N : ℝ)) ^ 14 := by ring
    have hK_lt14 : 64 * C₃ < C₂ * ε₀ * (Real.log (N : ℝ)) ^ 14 :=
      lt_of_lt_of_le hK_lt (mul_le_mul_of_nonneg_left hlog_le14 (by positivity))
    calc
      (64 * C₃) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16)
          < (C₂ * ε₀ * (Real.log (N : ℝ)) ^ 14) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 16) :=
            mul_lt_mul_of_pos_right hK_lt14 (by positivity)
      _ = (ε₀ / 2) * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
            have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
            field_simp [hne]
  exact htot_unc.trans_lt ((add_lt_add hpart1_lt hpart2_lt).trans_eq (by ring))

/-- **Unconditional `o(W)` Boundary Discharge for `triprimeUncoveredTriples`**:
At `z = D = ⌊N^{27/100}⌋₊`, the raw number of uncovered boundary triples
`(triprimeUncoveredTriples ⌊N^{27/100}⌋₊ ⌊N^{27/100}⌋₊ N).card` is `O(N / (log N)^{16})`,
strictly smaller than `ε₀ * twinSieveScale C₂ N` eventually for every `C₂ > 0` and `ε₀ > 0`. -/
theorem eventually_triprimeUncoveredTriples_card_lt
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ((triprimeUncoveredTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) <
        ε₀ * twinSieveScale C₂ N :=
  eventually_triprimeUncovered_abstract hC₂ (le_refl ((3 : ℝ) ^ 18)) hε₀

/-- Expected `1 / φ(d)` arithmetic-progression main term on decoupled triprime box `b` at modulus `d`. -/
noncomputable def triprimeDecoupledMainTerm (z N b d : ℕ) : ℝ :=
  (1 / (Nat.totient d : ℝ)) *
    (∑ l ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun l => Nat.Coprime l d),
      triprimeSemiprimeCoeff z N b l) *
    ((((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
      (fun q₃ => Nat.Prime q₃ ∧ Nat.Coprime q₃ d)).card : ℕ) : ℝ)

/-- Exact uncoupled Type-II bilinear arithmetic-progression discrepancy on decoupled box `b`. -/
noncomputable def triprimeDecoupledDiscrepancy (z N b d : ℕ) : ℝ :=
  (∑ l ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
    triprimeSemiprimeCoeff z N b l *
      ((((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
        (fun q₃ => Nat.Prime q₃ ∧ d ∣ (l * q₃ - 2))).card : ℕ) : ℝ)) -
    triprimeDecoupledMainTerm z N b d

/-- **Decoupled Switched Linear-Sieve Bound Separating Boundary, `1 / φ(d)` Main Term, and
Well-Factorable Uncoupled Type-II Bilinear Remainder**:
For `z ≤ D` and any upper-bound sieve weight `lamPlus : ℕ → ℝ` up to `D_switch` (`1 ≤ D_switch`),
`(siftedTriprimeShifts z D N).card` is bounded by the uncovered boundary count
`(triprimeUncoveredTriples z D N).card` plus the decoupled `1 / φ(d)` main term plus the pure
uncoupled Type-II bilinear progression discrepancy across `triprimeDecoupledBoxes D N`. -/
theorem siftedTriprimeShifts_card_le_decoupledMain_add_discrepancy
    {z D N D_switch : ℕ} (_hDs : 1 ≤ D_switch) (lamPlus : ℕ → ℝ)
    (hnn : ∀ n : ℕ, 1 ≤ n →
      0 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ n then lamPlus d else 0)
    (hprime : ∀ p : ℕ, Nat.Prime p → D < p →
      1 ≤ ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ p then lamPlus d else 0) :
    ((siftedTriprimeShifts z D N).card : ℝ) ≤
      ((triprimeUncoveredTriples z D N).card : ℝ) +
        (∑ d ∈ Finset.Icc 1 D_switch,
          lamPlus d *
            ∑ b ∈ triprimeDecoupledBoxes D N, triprimeDecoupledMainTerm z N b d) +
        (∑ d ∈ Finset.Icc 1 D_switch,
          lamPlus d *
            ∑ b ∈ triprimeDecoupledBoxes D N, triprimeDecoupledDiscrepancy z N b d) := by
  let M₃ := orderedTriprimeTriples z D N
  let P₃ := M₃.filter (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))
  let Cov := (triprimeDecoupledBoxes D N).biUnion (triprimeBoxTriples z N)
  let W (m : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 D_switch, if d ∣ m then lamPlus d else 0
  -- Step 1: `(siftedTriprimeShifts z D N).card ≤ P₃.card`:
  have hbij_card : (siftedTriprimeShifts z D N).card ≤ P₃.card := by
    have hinj_map : ∀ p ∈ siftedTriprimeShifts z D N,
        ∃ t ∈ P₃, t.1 * t.2.1 * t.2.2 - 2 = p := by
      intro p hp
      simp only [siftedTriprimeShifts, siftedTwinCandidates, Finset.mem_filter,
        Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨⟨hDp, hpN⟩, hp_prime, hrough⟩, hΩ3⟩
      rcases exists_ordered_triprime_of_bigOmega_eq_three hrough hΩ3 with
        ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hzq₁, hq₁₂, hq₂₃, hmul⟩
      refine ⟨(q₁, q₂, q₃), ?_, by dsimp; omega⟩
      simp only [P₃, M₃, orderedTriprimeTriples, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_Icc]
      refine ⟨⟨(q₁, q₂), ?_, q₃, ⟨⟨hq₂₃, ?_⟩, hq₃, by dsimp; omega⟩, rfl⟩, ?_⟩
      · simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hq₁_le : q₁ ≤ N + 2 := by
          have : 1 ≤ q₂ * q₃ := Nat.mul_pos hq₂.pos hq₃.pos
          have : q₁ * 1 ≤ q₁ * (q₂ * q₃) := Nat.mul_le_mul_left q₁ this
          rw [← mul_assoc, hmul] at this; omega
        have hq₂_le : q₂ ≤ N + 2 := by
          have : 1 ≤ q₁ * q₃ := Nat.mul_pos hq₁.pos hq₃.pos
          have : 1 * q₂ ≤ (q₁ * q₃) * q₂ := Nat.mul_le_mul_right q₂ this
          have hrew : (q₁ * q₃) * q₂ = q₁ * q₂ * q₃ := by ring
          rw [hrew, hmul] at this; omega
        have hsq : q₁ * q₂ * q₂ ≤ N + 2 := by
          have : q₁ * q₂ * q₂ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) hq₂₃
          omega
        exact ⟨⟨⟨hzq₁, hq₁_le⟩, ⟨le_trans hzq₁ hq₁₂, hq₂_le⟩⟩, hq₁, hq₂, hq₁₂, hsq⟩
      · exact (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁.pos hq₂.pos)).mpr
          (by rw [mul_comm, hmul]; omega)
      · have heq_p : q₁ * q₂ * q₃ - 2 = p := by omega
        rwa [heq_p]
    have hsurj_img : siftedTriprimeShifts z D N ⊆
        P₃.image (fun t => t.1 * t.2.1 * t.2.2 - 2) := by
      intro p hp
      rcases hinj_map p hp with ⟨t, ht, htp⟩
      exact Finset.mem_image.mpr ⟨t, ht, htp⟩
    exact (Finset.card_le_card hsurj_img).trans Finset.card_image_le
  -- Step 2: Split `P₃ = (P₃ \ Cov) ∪ (P₃ ∩ Cov)` where `P₃ \ Cov ⊆ triprimeUncoveredTriples z D N`:
  have hP_split : P₃.card ≤ (triprimeUncoveredTriples z D N).card + (P₃ ∩ Cov).card := by
    have hsdiff_inter : P₃ = (P₃ \ Cov) ∪ (P₃ ∩ Cov) := (Finset.sdiff_union_inter P₃ Cov).symm
    have h1 : P₃.card ≤ (P₃ \ Cov).card + (P₃ ∩ Cov).card := by
      conv_lhs => rw [hsdiff_inter]
      exact Finset.card_union_le _ _
    have hsub : P₃ \ Cov ⊆ triprimeUncoveredTriples z D N :=
      Finset.sdiff_subset_sdiff (Finset.filter_subset _ M₃) ( Finset.Subset.refl _)
    exact h1.trans (Nat.add_le_add_right (Finset.card_le_card hsub) _)
  -- Every `t ∈ triprimeBoxTriples z N b` (`b ∈ triprimeDecoupledBoxes D N`) has `D + 2 < t.1 * t.2.1 * t.2.2`:
  have hbox_gt_D : ∀ b ∈ triprimeDecoupledBoxes D N, ∀ t ∈ triprimeBoxTriples z N b,
      D + 2 < t.1 * t.2.1 * t.2.2 := by
    intro b hb t ht
    unfold triprimeDecoupledBoxes at hb
    have hlow : D + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) := (Finset.mem_filter.mp hb).2.1
    unfold triprimeBoxTriples at ht
    rcases Finset.mem_image.mp ht with ⟨⟨⟨q₁, q₂⟩, q₃⟩, hprod, rfl⟩
    rcases Finset.mem_product.mp hprod with ⟨hpq, hq₃⟩
    have hl_gt : triL₁ N b < q₁ * q₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpq).2.1).1
    have hq_gt : triQ₁ N b < q₃ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₃).1).1
    dsimp
    calc D + 2 < (triL₁ N b + 1) * (triQ₁ N b + 1) := hlow
      _ ≤ (q₁ * q₂) * q₃ := Nat.mul_le_mul (by omega) (by omega)
  -- Bound `(P₃ ∩ Cov).card ≤ ∑ b ∈ triprimeDecoupledBoxes D N, ∑ t ∈ triprimeBoxTriples z N b, W (Πt - 2)`:
  have hcov_sieve :
      ((P₃ ∩ Cov).card : ℝ) ≤
        ∑ b ∈ triprimeDecoupledBoxes D N,
          ∑ t ∈ triprimeBoxTriples z N b, W (t.1 * t.2.1 * t.2.2 - 2) := by
    have hsub_u : P₃ ∩ Cov ⊆
        (triprimeDecoupledBoxes D N).biUnion
          (fun b => (triprimeBoxTriples z N b).filter
            (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))) := by
      intro t ht
      rcases Finset.mem_inter.mp ht with ⟨htP, htCov⟩
      have hpr : Nat.Prime (t.1 * t.2.1 * t.2.2 - 2) := (Finset.mem_filter.mp htP).2
      rcases Finset.mem_biUnion.mp htCov with ⟨b, hb, htb⟩
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨htb, hpr⟩⟩
    have hcard_u : ((P₃ ∩ Cov).card : ℝ) ≤
        ∑ b ∈ triprimeDecoupledBoxes D N,
          (((triprimeBoxTriples z N b).filter
            (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
      have h1 := (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
      exact_mod_cast h1
    refine hcard_u.trans (Finset.sum_le_sum fun b hb => ?_)
    let Tb := triprimeBoxTriples z N b
    let Pb := Tb.filter (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))
    calc
      (Pb.card : ℝ) = ∑ _t ∈ Pb, (1 : ℝ) := by simp
      _ ≤ ∑ t ∈ Pb, W (t.1 * t.2.1 * t.2.2 - 2) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rcases Finset.mem_filter.mp ht with ⟨htT, hpr⟩
            have hgt := hbox_gt_D b hb t htT
            exact hprime _ hpr (by omega)
      _ ≤ ∑ t ∈ Tb, W (t.1 * t.2.1 * t.2.2 - 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Tb) fun t ht _ => ?_
            have hgt := hbox_gt_D b hb t ht
            exact hnn _ (by omega)
  -- Swap `b, t` with `d ∈ Icc 1 D_switch` and rewrite via `MainTerm + Discrepancy`:
  have hW_eq :
      (∑ b ∈ triprimeDecoupledBoxes D N,
        ∑ t ∈ triprimeBoxTriples z N b, W (t.1 * t.2.1 * t.2.2 - 2)) =
      (∑ d ∈ Finset.Icc 1 D_switch,
        lamPlus d * ∑ b ∈ triprimeDecoupledBoxes D N, triprimeDecoupledMainTerm z N b d) +
      (∑ d ∈ Finset.Icc 1 D_switch,
        lamPlus d * ∑ b ∈ triprimeDecoupledBoxes D N, triprimeDecoupledDiscrepancy z N b d) := by
    rw [← Finset.sum_add_distrib]
    have hadd_md : ∀ d ∈ Finset.Icc 1 D_switch,
        lamPlus d * (∑ b ∈ triprimeDecoupledBoxes D N, triprimeDecoupledMainTerm z N b d) +
          lamPlus d * (∑ b ∈ triprimeDecoupledBoxes D N, triprimeDecoupledDiscrepancy z N b d) =
        ∑ b ∈ triprimeDecoupledBoxes D N,
          lamPlus d *
            (((triprimeBoxTriples z N b).filter
              (fun t => d ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
      intro d _
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      unfold triprimeDecoupledDiscrepancy
      rw [add_sub_cancel, triprimeBoxTriples_dvd_card_eq_decoupledBilinear]
    rw [Finset.sum_congr rfl hadd_md, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp [W]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter]
    simp [mul_comm (lamPlus d)]
  have hcast_bij : ((siftedTriprimeShifts z D N).card : ℝ) ≤
      ((triprimeUncoveredTriples z D N).card : ℝ) + ((P₃ ∩ Cov).card : ℝ) := by
    exact_mod_cast (hbij_card.trans hP_split)
  linarith

/-! ### Part 3: Modulus-2 (`δ₂`) Obstruction, `IsOddWellFactorable`, and Exact Box-Count Loss -/

/-- **Odd-Supported Well-Factorable Weight of Level `Q`**:
A Fouvry–Iwaniec / BFI well-factorable weight supported exclusively on odd moduli `1 ≤ d ≤ Q`
(`lam d = 0` for every even `d`). Because every odd triprime shift `q₁ * q₂ * q₃ - 2` (`qᵢ ≥ 3`)
is odd, restricting the switched linear sieve and its remainder hypothesis to odd moduli removes
the modulus-`2` (`δ₂`) obstruction while remaining exact for primality of `q₁ * q₂ * q₃ - 2`. -/
def IsOddWellFactorable (Q : ℝ) (lam : ℕ → ℝ) : Prop :=
  IsWellFactorable Q lam ∧ ∀ d : ℕ, Even d → lam d = 0

/-- `brunPairSieveWeight y` vanishes identically on all even moduli `d`. -/
theorem brunPairSieveWeight_eq_zero_of_even (y : ℕ) {d : ℕ} (hd : Even d) :
    brunPairSieveWeight y d = 0 := by
  unfold brunPairSieveWeight
  have hd_ne1 : d ≠ 1 := by
    rcases hd with ⟨k, rfl⟩; omega
  have hd_not_p : d ∉ (Finset.Icc 3 y).filter Nat.Prime := by
    intro hmem
    rcases Finset.mem_filter.mp hmem with ⟨hIcc, hp⟩
    have h3 : 3 ≤ d := (Finset.mem_Icc.mp hIcc).1
    have h2dvd : 2 ∣ d := even_iff_two_dvd.mp hd
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h21 | h2d
    · omega
    · omega
  have hd_not_s : d ∉ smallOddSemiprimes y := by
    intro hmem
    unfold smallOddSemiprimes smallOddPrimePairs at hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨p₁, p₂⟩, hpq, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpq
    have h2dvd : 2 ∣ p₁ * p₂ := even_iff_two_dvd.mp hd
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2dvd with h2p₁ | h2p₂
    · rcases hpq.1.1.2.eq_one_or_self_of_dvd 2 h2p₁ with h | h <;> omega
    · rcases hpq.1.2.2.eq_one_or_self_of_dvd 2 h2p₂ with h | h <;> omega
  simp [hd_ne1, hd_not_p, hd_not_s]

/-- `brunPairSieveWeight y` satisfies `IsOddWellFactorable Q` whenever `1 ≤ y` and `(y : ℝ)^4 ≤ Q`. -/
theorem isOddWellFactorable_brunPairSieveWeight
    {y : ℕ} {Q : ℝ} (hy : 1 ≤ y) (hQ : (y : ℝ) ^ 4 ≤ Q) :
    IsOddWellFactorable Q (brunPairSieveWeight y) :=
  ⟨isWellFactorable_brunPairSieveWeight hy hQ, fun _ hd => brunPairSieveWeight_eq_zero_of_even y hd⟩

/-- **Modulus-2 (`δ₂`) Well-Factorability Counterexample**:
For every level `Q ≥ 4`, the indicator `δ₂(d) = 1_{d = 2}` is well-factorable of level `Q`,
since any factorization `Q = Q₁ * Q₂` (`1 ≤ Q₁, Q₂`) has `2 ≤ Q₁` or `2 ≤ Q₂`. -/
theorem isWellFactorable_delta_two {Q : ℝ} (hQ : 4 ≤ Q) :
    IsWellFactorable Q (fun d => if d = 2 then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases hd with rfl | hgt
    · simp
    · have hne2 : d ≠ 2 := by
        intro h2; subst h2; norm_num at hgt; linarith
      simp [hne2]
  · intro Q₁ Q₂ hQ₁ hQ₂ hQ_mul
    let δ₁ : ℕ → ℝ := fun d => if d = 1 then 1 else 0
    let δ₂ : ℕ → ℝ := fun d => if d = 2 then 1 else 0
    have hδ₁_ok : ∀ X : ℝ, 1 ≤ X → ∀ d : ℕ, |δ₁ d| ≤ 1 ∧ ((d = 0 ∨ X < (d : ℝ)) → δ₁ d = 0) := by
      intro X hX d
      dsimp [δ₁]
      refine ⟨by split_ifs <;> norm_num, fun hd => ?_⟩
      rcases hd with rfl | hgt
      · simp
      · have hne1 : d ≠ 1 := by intro h1; subst h1; norm_num at hgt; linarith
        simp [hne1]
    have hδ₂_ok : ∀ X : ℝ, 2 ≤ X → ∀ d : ℕ, |δ₂ d| ≤ 1 ∧ ((d = 0 ∨ X < (d : ℝ)) → δ₂ d = 0) := by
      intro X hX d
      dsimp [δ₂]
      refine ⟨by split_ifs <;> norm_num, fun hd => ?_⟩
      rcases hd with rfl | hgt
      · simp
      · have hne2 : d ≠ 2 := by intro h2; subst h2; norm_num at hgt; linarith
        simp [hne2]
    have hge2 : 2 ≤ Q₁ ∨ 2 ≤ Q₂ := by
      by_contra h
      push Not at h
      have : Q₁ * Q₂ < 4 := by nlinarith
      linarith
    rcases hge2 with hQ₁_ge | hQ₂_ge
    · refine ⟨δ₂, δ₁, hδ₂_ok Q₁ hQ₁_ge, hδ₁_ok Q₂ hQ₂, fun d hd => ?_⟩
      rw [Finset.sum_eq_single (d, 1)]
      · dsimp [δ₁, δ₂]; simp
      · rintro ⟨a, b⟩ hab hne
        have hmul : a * b = d := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have hb_ne1 : b ≠ 1 := by
          intro hb1; subst hb1; rw [mul_one] at hmul; subst hmul; exact hne rfl
        simp [δ₁, hb_ne1]
      · intro hnot
        exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one d, by omega⟩) hnot
    · refine ⟨δ₁, δ₂, hδ₁_ok Q₁ hQ₁, hδ₂_ok Q₂ hQ₂_ge, fun d hd => ?_⟩
      rw [Finset.sum_eq_single (1, d)]
      · dsimp [δ₁, δ₂]; simp
      · rintro ⟨a, b⟩ hab hne
        have hmul : a * b = d := (Nat.mem_divisorsAntidiagonal.mp hab).1
        have ha_ne1 : a ≠ 1 := by
          intro ha1; subst ha1; rw [one_mul] at hmul; subst hmul; exact hne rfl
        simp [δ₁, ha_ne1]
      · intro hnot
        exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul d, by omega⟩) hnot

/-- **Exact Modulus-2 Main Term on Any Odd-Prime Box**:
Whenever `3 ≤ z` and `2 ≤ triQ₁ N b`, every triprime factor in `triprimeBoxTriples z N b` is odd
while `φ(2) = 1`, so `triprimeDecoupledMainTerm z N b 2` equals the full box count
`((triprimeBoxTriples z N b).card : ℝ)`. -/
theorem triprimeDecoupledMainTerm_at_two
    {z N b : ℕ} (hz : 3 ≤ z) (hq1 : 2 ≤ triQ₁ N b) :
    triprimeDecoupledMainTerm z N b 2 = ((triprimeBoxTriples z N b).card : ℝ) := by
  have hcard_eq :
      ((triprimeBoxTriples z N b).card : ℝ) =
        ∑ l ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
          triprimeSemiprimeCoeff z N b l *
            ((((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter Nat.Prime).card : ℕ) : ℝ) := by
    have h1 := triprimeBoxTriples_dvd_card_eq_decoupledBilinear z N b 1
    simp only [one_dvd, and_true, Finset.filter_true] at h1
    exact h1
  unfold triprimeDecoupledMainTerm
  have hphi2 : (Nat.totient 2 : ℝ) = 1 := by
    have : Nat.totient 2 = 1 := by decide
    exact_mod_cast this
  rw [hphi2, div_one, one_mul]
  have hq_filt :
      (Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter (fun q₃ => Nat.Prime q₃ ∧ Nat.Coprime q₃ 2) =
        (Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter Nat.Prime := by
    refine Finset.filter_congr fun q₃ hq₃ => ?_
    have hq₃_gt2 : 2 < q₃ := lt_of_le_of_lt hq1 (Finset.mem_Ioc.mp hq₃).1
    refine ⟨fun h => h.1, fun hp => ⟨hp, ?_⟩⟩
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2 => by
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega) |>.symm
  rw [hq_filt]
  have hl_sum :
      (∑ l ∈ (Finset.Ioc (triL₁ N b) (triL₂ N b)).filter (fun l => Nat.Coprime l 2),
        triprimeSemiprimeCoeff z N b l) =
      ∑ l ∈ Finset.Ioc (triL₁ N b) (triL₂ N b), triprimeSemiprimeCoeff z N b l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hcop
    · rfl
    · symm
      unfold triprimeSemiprimeCoeff
      suffices hemp :
          ((orderedTriprimeBasePairs z N).filter (fun pq => pq.2 ≤ triQ₁ N b ∧ pq.1 * pq.2 = l)) = ∅ by
        rw [hemp]; simp
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨q₁, q₂⟩ hmem
      rcases Finset.mem_filter.mp hmem with ⟨hbase, _, hmul⟩
      simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hbase
      have hq₁_gt2 : 2 < q₁ := by omega
      have hq₂_gt2 : 2 < q₂ := by omega
      have hq₁_cop : Nat.Coprime q₁ 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2 => by
          rcases hbase.2.1.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega)).symm
      have hq₂_cop : Nat.Coprime q₂ 2 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2 => by
          rcases hbase.2.2.1.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega)).symm
      rw [← hmul] at hcop
      exact hcop (hq₁_cop.mul_left hq₂_cop)
  rw [hl_sum, hcard_eq, ← Finset.sum_mul]

/-- **Exact Modulus-2 Discrepancy Obstruction**:
Whenever `3 ≤ z` and `2 ≤ triQ₁ N b`, every covered triprime shift `l * q₃ - 2` is odd, so no
term is divisible by `2` and `triprimeDecoupledDiscrepancy z N b 2 = -((triprimeBoxTriples z N b).card : ℝ)`.
Combined with `isWellFactorable_delta_two`, this proves that quantifying a small remainder over all
`IsWellFactorable` weights (without odd support) is obstructed at `d = 2`. -/
theorem triprimeDecoupledDiscrepancy_at_two
    {z N b : ℕ} (hz : 3 ≤ z) (hq1 : 2 ≤ triQ₁ N b) :
    triprimeDecoupledDiscrepancy z N b 2 = -((triprimeBoxTriples z N b).card : ℝ) := by
  unfold triprimeDecoupledDiscrepancy
  rw [triprimeDecoupledMainTerm_at_two hz hq1]
  have hzero :
      (∑ l ∈ Finset.Ioc (triL₁ N b) (triL₂ N b),
        triprimeSemiprimeCoeff z N b l *
          ((((Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
            (fun q₃ => Nat.Prime q₃ ∧ 2 ∣ (l * q₃ - 2))).card : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hcoeff : triprimeSemiprimeCoeff z N b l = 0
    · rw [hcoeff, zero_mul]
    · have hl_odd : Odd l := by
        unfold triprimeSemiprimeCoeff at hcoeff
        have hpos : 0 < ((orderedTriprimeBasePairs z N).filter
            (fun pq => pq.2 ≤ triQ₁ N b ∧ pq.1 * pq.2 = l)).card := by
          by_contra hc
          have h0 : ((orderedTriprimeBasePairs z N).filter
              (fun pq => pq.2 ≤ triQ₁ N b ∧ pq.1 * pq.2 = l)).card = 0 := by omega
          exact hcoeff (by simp [h0])
        rcases Finset.card_pos.mp hpos with ⟨⟨q₁, q₂⟩, hmem⟩
        rcases Finset.mem_filter.mp hmem with ⟨hbase, _, hmul⟩
        simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hbase
        have hq₁_odd : Odd q₁ := hbase.2.1.odd_of_ne_two (by omega)
        have hq₂_odd : Odd q₂ := hbase.2.2.1.odd_of_ne_two (by omega)
        rw [← hmul]
        exact hq₁_odd.mul hq₂_odd
      have hemp :
          (Finset.Ioc (triQ₁ N b) (triQ₂ N b)).filter
            (fun q₃ => Nat.Prime q₃ ∧ 2 ∣ (l * q₃ - 2)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q₃ hmem
        rcases Finset.mem_filter.mp hmem with ⟨hIoc, hp, h2dvd⟩
        have hq₃_gt2 : 2 < q₃ := lt_of_le_of_lt hq1 (Finset.mem_Ioc.mp hIoc).1
        have hq₃_odd : Odd q₃ := hp.odd_of_ne_two (by omega)
        have hprod_odd : Odd (l * q₃) := hl_odd.mul hq₃_odd
        have hge2 : 2 ≤ l * q₃ := by
          rcases hl_odd with ⟨a, rfl⟩
          nlinarith
        rcases hprod_odd with ⟨k, hk⟩
        have hsub : l * q₃ - 2 = 2 * (k - 1) + 1 := by omega
        rw [hsub] at h2dvd
        omega
      rw [hemp]; simp
  rw [hzero, zero_sub]

/-- **Polynomial-in-`log N` Box Count of `triprimeDecoupledBoxes D N`**:
Every decoupled triprime box arises from `(lShells ×ˢ subs) ×ˢ (qShells ×ˢ subs)`, giving
`(triprimeDecoupledBoxes D N).card ≤ (Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2`
(`= O((log N)^{38})`). -/
theorem triprimeDecoupledBoxes_card_le (D N : ℕ) :
    (triprimeDecoupledBoxes D N).card ≤
      (Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2 := by
  unfold triprimeDecoupledBoxes
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_range]
  have hl_le : (Finset.Icc (triLCutoffExp N) (Nat.log 2 (N + 2))).card ≤ Nat.log 2 (N + 2) + 1 := by
    rw [Nat.card_Icc]; omega
  have hq_le : (Finset.Icc (triQCutoffExp N) (Nat.log 2 (N + 2))).card ≤ Nat.log 2 (N + 2) + 1 := by
    rw [Nat.card_Icc]; omega
  calc
    (Finset.Icc (triLCutoffExp N) (Nat.log 2 (N + 2))).card * fineSubdivStep N *
        ((Finset.Icc (triQCutoffExp N) (Nat.log 2 (N + 2))).card * fineSubdivStep N)
      ≤ (Nat.log 2 (N + 2) + 1) * fineSubdivStep N *
          ((Nat.log 2 (N + 2) + 1) * fineSubdivStep N) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hl_le) (Nat.mul_le_mul_right _ hq_le)
    _ = (Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2 := by ring

/-- **Per-Box to Summed-Box Discrepancy Transfer**:
If every individual decoupled box `b ∈ triprimeDecoupledBoxes D N` satisfies a well-factorable
Type-II progression bound `≤ B`, then the summed discrepancy across all decoupled boxes is bounded
by `((Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2 : ℝ) * B` (`O((log N)^{38} * B)`). -/
theorem abs_sum_triprimeDecoupledDiscrepancy_le_of_boxBound
    {z D N D_max : ℕ} {lam : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hbox : ∀ b ∈ triprimeDecoupledBoxes D N,
      |∑ d ∈ Finset.Icc 1 D_max, lam d * triprimeDecoupledDiscrepancy z N b d| ≤ B) :
    |∑ d ∈ Finset.Icc 1 D_max,
        lam d * ∑ b ∈ triprimeDecoupledBoxes D N, triprimeDecoupledDiscrepancy z N b d| ≤
      (((Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2 : ℕ) : ℝ) * B := by
  have hswap :
      (∑ d ∈ Finset.Icc 1 D_max,
        lam d * ∑ b ∈ triprimeDecoupledBoxes D N, triprimeDecoupledDiscrepancy z N b d) =
      ∑ b ∈ triprimeDecoupledBoxes D N,
        ∑ d ∈ Finset.Icc 1 D_max, lam d * triprimeDecoupledDiscrepancy z N b d := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  calc
    |∑ b ∈ triprimeDecoupledBoxes D N,
        ∑ d ∈ Finset.Icc 1 D_max, lam d * triprimeDecoupledDiscrepancy z N b d|
      ≤ ∑ b ∈ triprimeDecoupledBoxes D N,
          |∑ d ∈ Finset.Icc 1 D_max, lam d * triprimeDecoupledDiscrepancy z N b d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ triprimeDecoupledBoxes D N, B := Finset.sum_le_sum hbox
    _ = ((triprimeDecoupledBoxes D N).card : ℝ) * B := by simp
    _ ≤ (((Nat.log 2 (N + 2) + 1) ^ 2 * (fineSubdivStep N) ^ 2 : ℕ) : ℝ) * B :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (triprimeDecoupledBoxes_card_le D N)) hB

end TruthMines.TwinPrimeParityBarrier
