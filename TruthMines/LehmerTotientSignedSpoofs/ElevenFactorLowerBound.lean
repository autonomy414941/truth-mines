import Mathlib.Tactic.NormNum.Prime
import TruthMines.LehmerTotientSignedSpoofs.SignedPrimeObstructions

/-!
# Unconditional Eleven-Factor Lower Bound and Sharpness of Pairwise C-Compatibility

Combining the universal index bound `2 ≤ k`, the Signed Lieuwens Mod-3 Dichotomy (`3 ∈ F` xor
`-3 ∈ F → 4 ≤ k`, while `3 ∈ F ∧ -3 ∈ F` collapses `{+3, -3}` to combined Euler factor `9 / 8`
and forces `p % 3 = 2` on all remaining positive prime bases), and an exact five-branch
C-compatibility Euler-product monotonicity engine, this module proves:

* **`distinctSignedPrimeLehmer_posPrimes_card_ge_eleven`**:
  Every distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1` contains at least
  `11` positive primes (`11 ≤ (posPrimes F).card`).
* **`distinctSignedPrimeLehmer_card_ge_eleven` and `distinctSignedPrimeLehmer_card_ge_twelve_of_neg`**:
  Every distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1` satisfies
  `11 ≤ F.card`, and `12 ≤ F.card` whenever `F` contains at least one negative prime (advancing
  Molnar and Singh's `arXiv:2409.17076v2` Section 5 open problem across all signed-prime tuples of
  size at most `10`, and all genuinely signed tuples of size at most `11`).
* **`isLehmerNumber_primeFactors_card_ge_eleven`**:
  Every classical Lehmer number `n` has at least `11` distinct prime factors
  (`11 ≤ n.primeFactors.card`).
* **`pairwise_c_compatible_euler_barrier_eleven` (Method Sharpness / Obstruction)**:
  The explicit `11`-element set `{5, 7, 13, 17, 19, 23, 37, 59, 67, 73, 83}` consists of primes
  `≥ 5`, is pairwise C-compatible (`∀ p, q ∈ S, ¬ (p ∣ q - 1)`), and strictly exceeds Euler
  threshold `2` (`2 * ∏ p ∈ S, (p - 1) < ∏ p ∈ S, p`). Hence `11` is the **exact sharp ceiling**
  of any lower-bound argument relying solely on pairwise C-compatibility, the mod-3 Lieuwens
  dichotomy, and Euler-product monotonicity.
-/

set_option autoImplicit false

namespace TruthMines.LehmerTotientSignedSpoofs

private theorem list_map_sub_one_prod_le (L : List ℕ) :
    (L.map (fun x => x - 1)).prod ≤ L.prod := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le a 1) ih

/-- **Ordered-List Euler Product Dominance**:
If `L : List ℕ` is strictly increasing with `2 ≤ x ≤ B` for every `x ∈ L`, then every finite set
`S : Finset ℕ` of cardinality `S.card ≤ L.length` whose elements satisfy `p ∈ L ∨ B < p` obeys
`(∏_{x ∈ L} (x - 1)) * (∏_{p ∈ S} p) ≤ (∏_{x ∈ L} x) * (∏_{p ∈ S} (p - 1))`. -/
theorem euler_prod_le_list_of_threshold (L : List ℕ) (B : ℕ)
    (hsort : L.Pairwise (· < ·)) (hge2 : ∀ x ∈ L, 2 ≤ x) (hLB : ∀ x ∈ L, x ≤ B)
    (S : Finset ℕ) (hcard : S.card ≤ L.length) (hSB : ∀ p ∈ S, p ∈ L ∨ B < p) :
    (L.map (fun x => x - 1)).prod * (∏ p ∈ S, p) ≤
      L.prod * (∏ p ∈ S, (p - 1)) := by
  classical
  induction L generalizing S with
  | nil =>
    have hempty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hempty
    simp
  | cons a rest ih =>
    obtain ⟨harest, hsort_rest⟩ := List.pairwise_cons.mp hsort
    have hge2_a : 2 ≤ a := hge2 a (by simp)
    have hge2_rest : ∀ x ∈ rest, 2 ≤ x := fun x hx => hge2 x (by simp [hx])
    have hLB_a : a ≤ B := hLB a (by simp)
    have hLB_rest : ∀ x ∈ rest, x ≤ B := fun x hx => hLB x (by simp [hx])
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp only [Finset.prod_empty, mul_one]
      exact list_map_sub_one_prod_le (a :: rest)
    · have hex : ∃ p₀ ∈ S, a ≤ p₀ ∧ ∀ p ∈ S.erase p₀, p ∈ rest ∨ B < p := by
        by_cases ha : a ∈ S
        · refine ⟨a, ha, le_refl a, ?_⟩
          intro p hp
          obtain ⟨hpne, hpS⟩ := Finset.mem_erase.mp hp
          rcases hSB p hpS with hmem | hgt
          · rcases List.mem_cons.mp hmem with rfl | hrest
            · exact False.elim (hpne rfl)
            · exact Or.inl hrest
          · exact Or.inr hgt
        · rcases hSne with ⟨p₀, hp₀⟩
          have hall_rest : ∀ p ∈ S, p ∈ rest ∨ B < p := by
            intro p hp
            rcases hSB p hp with hmem | hgt
            · rcases List.mem_cons.mp hmem with rfl | hrest
              · exact False.elim (ha hp)
              · exact Or.inl hrest
            · exact Or.inr hgt
          have hap₀ : a ≤ p₀ := by
            rcases hall_rest p₀ hp₀ with hrest | hgt
            · exact le_of_lt (harest p₀ hrest)
            · exact le_of_lt (lt_of_le_of_lt hLB_a hgt)
          refine ⟨p₀, hp₀, hap₀, fun p hp => hall_rest p (Finset.mem_of_mem_erase hp)⟩
      rcases hex with ⟨p₀, hp₀, hap₀, hS'_B⟩
      have hcard' : (S.erase p₀).card ≤ rest.length := by
        have hc : (S.erase p₀).card + 1 = S.card := Finset.card_erase_add_one hp₀
        simp only [List.length_cons] at hcard
        omega
      have hstep_ih := ih hsort_rest hge2_rest hLB_rest (S.erase p₀) hcard' hS'_B
      have hpair : (a - 1) * p₀ ≤ a * (p₀ - 1) := by
        have ha_eq : (a - 1) + 1 = a := by omega
        have hp_eq : (p₀ - 1) + 1 = p₀ := by omega
        have hle_sub : a - 1 ≤ p₀ - 1 := by omega
        calc (a - 1) * p₀
            = (a - 1) * ((p₀ - 1) + 1) := by rw [hp_eq]
          _ = (a - 1) * (p₀ - 1) + (a - 1) := by ring
          _ ≤ (a - 1) * (p₀ - 1) + (p₀ - 1) := Nat.add_le_add_left hle_sub _
          _ = ((a - 1) + 1) * (p₀ - 1) := by ring
          _ = a * (p₀ - 1) := by rw [ha_eq]
      have hmul := Nat.mul_le_mul hpair hstep_ih
      have hP_er : p₀ * (∏ p ∈ S.erase p₀, p) = ∏ p ∈ S, p :=
        Finset.mul_prod_erase S (fun p => p) hp₀
      have hQ_er : (p₀ - 1) * (∏ p ∈ S.erase p₀, (p - 1)) = ∏ p ∈ S, (p - 1) :=
        Finset.mul_prod_erase S (fun p => p - 1) hp₀
      simp only [List.map_cons, List.prod_cons]
      calc ((a - 1) * (List.map (fun x => x - 1) rest).prod) * (∏ p ∈ S, p)
          = ((a - 1) * (List.map (fun x => x - 1) rest).prod) *
              (p₀ * (∏ p ∈ S.erase p₀, p)) := by rw [hP_er]
        _ = ((a - 1) * p₀) * ((List.map (fun x => x - 1) rest).prod *
              (∏ p ∈ S.erase p₀, p)) := by ring
        _ ≤ (a * (p₀ - 1)) * (rest.prod * (∏ p ∈ S.erase p₀, (p - 1))) := hmul
        _ = (a * rest.prod) * ((p₀ - 1) * (∏ p ∈ S.erase p₀, (p - 1))) := by ring
        _ = (a * rest.prod) * (∏ p ∈ S, (p - 1)) := by rw [hQ_er]

private theorem finset_prod_ge_one {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x :=
  Nat.succ_le_of_lt (Finset.prod_pos fun x hx => Nat.lt_of_lt_of_le Nat.zero_lt_one (h x hx))

private theorem finset_prod_le_prod_succ (S : Finset ℕ) :
    (∏ q ∈ S, q) ≤ ∏ q ∈ S, (q + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hnot ih =>
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot]
    exact Nat.mul_le_mul (Nat.le_succ x) ih

private theorem finset_prod_lt_prod_succ {S : Finset ℕ} (hne : S.Nonempty) :
    (∏ q ∈ S, q) + 1 ≤ ∏ q ∈ S, (q + 1) := by
  classical
  rcases hne with ⟨q₀, hq₀⟩
  have hle_er : (∏ q ∈ S.erase q₀, q) ≤ ∏ q ∈ S.erase q₀, (q + 1) :=
    finset_prod_le_prod_succ (S.erase q₀)
  have hpos_er : 1 ≤ ∏ q ∈ S.erase q₀, (q + 1) :=
    finset_prod_ge_one (S.erase q₀) (fun q => q + 1) (fun _ _ => by omega)
  rw [← Finset.mul_prod_erase S (fun q => q) hq₀,
      ← Finset.mul_prod_erase S (fun q => q + 1) hq₀]
  calc q₀ * (∏ q ∈ S.erase q₀, q) + 1
      ≤ q₀ * (∏ q ∈ S.erase q₀, (q + 1)) + (∏ q ∈ S.erase q₀, (q + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left q₀ hle_er) hpos_er
    _ = (q₀ + 1) * (∏ q ∈ S.erase q₀, (q + 1)) := by ring

private theorem apply_list_ratio_bound {L : List ℕ} {B u v : ℕ}
    (hsort : L.Pairwise (· < ·)) (hge2 : ∀ x ∈ L, 2 ≤ x) (hLB : ∀ x ∈ L, x ≤ B)
    (hratio : u * L.prod ≤ v * (L.map (fun x => x - 1)).prod)
    (hQ_pos : 1 ≤ (L.map (fun x => x - 1)).prod)
    {S : Finset ℕ} (hcard : S.card ≤ L.length) (hSB : ∀ p ∈ S, p ∈ L ∨ B < p) :
    u * (∏ p ∈ S, p) ≤ v * (∏ p ∈ S, (p - 1)) := by
  have hdom := euler_prod_le_list_of_threshold L B hsort hge2 hLB S hcard hSB
  have h1 : (L.map (fun x => x - 1)).prod * (u * (∏ p ∈ S, p)) ≤
      (L.map (fun x => x - 1)).prod * (v * (∏ p ∈ S, (p - 1))) := by
    calc (L.map (fun x => x - 1)).prod * (u * (∏ p ∈ S, p))
        = u * ((L.map (fun x => x - 1)).prod * (∏ p ∈ S, p)) := by ring
      _ ≤ u * (L.prod * (∏ p ∈ S, (p - 1))) := Nat.mul_le_mul_left u hdom
      _ = (u * L.prod) * (∏ p ∈ S, (p - 1)) := by ring
      _ ≤ (v * (L.map (fun x => x - 1)).prod) * (∏ p ∈ S, (p - 1)) :=
          Nat.mul_le_mul_right _ hratio
      _ = (L.map (fun x => x - 1)).prod * (v * (∏ p ∈ S, (p - 1))) := by ring
  exact Nat.le_of_mul_le_mul_left h1 hQ_pos

/-- Complete list of odd primes up to `73`, certified without evaluating `Nat.minFac` recursion
inside `decide` by sieving with `{2, 3, 5, 7}` (`73 < 11² = 121`). -/
private def oddPrimesUpToSeventyThree : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private theorem prime_not_mod_zero_of_lt {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hlt : d < p) :
    p % d ≠ 0 := by
  intro hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl <;> omega

private theorem odd_sieve_le_seventy_three :
    ∀ n ∈ List.range 74,
      8 ≤ n → n % 2 ≠ 0 → n % 3 ≠ 0 → n % 5 ≠ 0 → n % 7 ≠ 0 →
      n ∈ oddPrimesUpToSeventyThree := by
  decide

private theorem prime_mem_oddPrimesUpToSeventyThree {p : ℕ}
    (hp : p.Prime) (h3 : 3 ≤ p) (hle : p ≤ 73) :
    p ∈ oddPrimesUpToSeventyThree := by
  by_cases h7 : p ≤ 7
  · have hcases : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · decide
    · exact absurd hp (by norm_num)
    · decide
    · exact absurd hp (by norm_num)
    · decide
  · exact odd_sieve_le_seventy_three p (List.mem_range.mpr (by omega)) (by omega)
      (prime_not_mod_zero_of_lt hp (by decide) (by omega))
      (prime_not_mod_zero_of_lt hp (by decide) (by omega))
      (prime_not_mod_zero_of_lt hp (by decide) (by omega))
      (prime_not_mod_zero_of_lt hp (by decide) (by omega))

private theorem mod_ne_zero_of_not_dvd {d m : ℕ} (h : ¬ (d ∣ m)) : m % d ≠ 0 :=
  fun h0 => h (Nat.dvd_of_mod_eq_zero h0)

private def listBranchAll : List ℕ := [5, 7, 13, 17, 19, 23, 37, 59, 67, 73]
private def listBranchNoTwentyThree : List ℕ := [5, 7, 13, 17, 19, 37, 47, 59, 67, 73]
private def listBranchNoThirteen : List ℕ := [5, 7, 17, 19, 23, 37, 47, 53, 59, 67]
private def listBranchNoSeven : List ℕ := [5, 13, 17, 19, 23, 29, 37, 43, 47, 53]
private def listBranchNoFive : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
private def listBranchModThreeTwo : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59]
private def listBranchGeThree : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private theorem filter_branch_all :
    ∀ n ∈ oddPrimesUpToSeventyThree,
      5 ≤ n → (n - 1) % 5 ≠ 0 → (n - 1) % 7 ≠ 0 → (n - 1) % 13 ≠ 0 → (n - 1) % 23 ≠ 0 →
      n ∈ listBranchAll := by decide

private theorem filter_branch_no_twenty_three :
    ∀ n ∈ oddPrimesUpToSeventyThree,
      5 ≤ n → n ≠ 23 → (n - 1) % 5 ≠ 0 → (n - 1) % 7 ≠ 0 → (n - 1) % 13 ≠ 0 →
      n ∈ listBranchNoTwentyThree := by decide

private theorem filter_branch_no_thirteen :
    ∀ n ∈ oddPrimesUpToSeventyThree,
      5 ≤ n → n ≠ 13 → n ≤ 67 → (n - 1) % 5 ≠ 0 → (n - 1) % 7 ≠ 0 →
      n ∈ listBranchNoThirteen := by decide

private theorem filter_branch_no_seven :
    ∀ n ∈ oddPrimesUpToSeventyThree,
      5 ≤ n → n ≠ 7 → n ≤ 53 → (n - 1) % 5 ≠ 0 →
      n ∈ listBranchNoSeven := by decide

private theorem filter_branch_no_five :
    ∀ n ∈ oddPrimesUpToSeventyThree,
      5 ≤ n → n ≠ 5 → n ≤ 41 →
      n ∈ listBranchNoFive := by decide

private theorem filter_mod_three_two_le_fifty_nine :
    ∀ n ∈ oddPrimesUpToSeventyThree,
      5 ≤ n → n ≤ 59 → n % 3 = 2 →
      n ∈ listBranchModThreeTwo := by decide

private theorem filter_odd_primes_le_thirty_one :
    ∀ n ∈ oddPrimesUpToSeventyThree,
      n ≤ 31 →
      n ∈ listBranchGeThree := by decide

private theorem ratio_branch_all :
    150 * listBranchAll.prod ≤ 299 * (listBranchAll.map (fun x => x - 1)).prod ∧
      1 ≤ (listBranchAll.map (fun x => x - 1)).prod := by
  simp only [listBranchAll, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num

private theorem ratio_branch_no_twenty_three :
    150 * listBranchNoTwentyThree.prod ≤
        299 * (listBranchNoTwentyThree.map (fun x => x - 1)).prod ∧
      1 ≤ (listBranchNoTwentyThree.map (fun x => x - 1)).prod := by
  simp only [listBranchNoTwentyThree, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num

private theorem ratio_branch_no_thirteen :
    150 * listBranchNoThirteen.prod ≤
        299 * (listBranchNoThirteen.map (fun x => x - 1)).prod ∧
      1 ≤ (listBranchNoThirteen.map (fun x => x - 1)).prod := by
  simp only [listBranchNoThirteen, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num

private theorem ratio_branch_no_seven :
    150 * listBranchNoSeven.prod ≤ 299 * (listBranchNoSeven.map (fun x => x - 1)).prod ∧
      1 ≤ (listBranchNoSeven.map (fun x => x - 1)).prod := by
  simp only [listBranchNoSeven, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num

private theorem ratio_branch_no_five :
    150 * listBranchNoFive.prod ≤ 299 * (listBranchNoFive.map (fun x => x - 1)).prod ∧
      1 ≤ (listBranchNoFive.map (fun x => x - 1)).prod := by
  simp only [listBranchNoFive, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num

private theorem ratio_branch_mod_three_two :
    18 * listBranchModThreeTwo.prod ≤
        31 * (listBranchModThreeTwo.map (fun x => x - 1)).prod ∧
      1 ≤ (listBranchModThreeTwo.map (fun x => x - 1)).prod := by
  simp only [listBranchModThreeTwo, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num

private theorem ratio_branch_ge_three :
    2 * listBranchGeThree.prod ≤ 7 * (listBranchGeThree.map (fun x => x - 1)).prod ∧
      1 ≤ (listBranchGeThree.map (fun x => x - 1)).prod := by
  simp only [listBranchGeThree, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num

/-- Five-branch C-compatibility Euler bound: any pairwise C-compatible set `S` of at most `10`
primes `≥ 5` satisfies `∏ p ∈ S, p < 2 * ∏ p ∈ S, (p - 1)`. -/
theorem c_compatible_primes_ge_five_card_le_ten_euler_lt_two
    {S : Finset ℕ} (hcard : S.card ≤ 10)
    (hprime : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p)
    (hcompat : ∀ p ∈ S, ∀ q ∈ S, ¬ (p ∣ (q - 1))) :
    (∏ p ∈ S, p) < 2 * (∏ p ∈ S, (p - 1)) := by
  have hQ_pos : 1 ≤ ∏ p ∈ S, (p - 1) :=
    finset_prod_ge_one S (fun p => p - 1) (fun p hp => by have := (hprime p hp).2; omega)
  have h150 : 150 * (∏ p ∈ S, p) ≤ 299 * (∏ p ∈ S, (p - 1)) := by
    by_cases h5 : 5 ∈ S
    · by_cases h7 : 7 ∈ S
      · by_cases h13 : 13 ∈ S
        · by_cases h23 : 23 ∈ S
          · refine apply_list_ratio_bound (L := listBranchAll) (B := 73)
              (by decide) (by decide) (by decide)
              ratio_branch_all.1 ratio_branch_all.2
              (by simpa [listBranchAll] using hcard) ?_
            intro p hp
            by_cases hle : p ≤ 73
            · have hmem := prime_mem_oddPrimesUpToSeventyThree
                (hprime p hp).1 (by have := (hprime p hp).2; omega) hle
              exact Or.inl (filter_branch_all p hmem (hprime p hp).2
                (mod_ne_zero_of_not_dvd (hcompat 5 h5 p hp))
                (mod_ne_zero_of_not_dvd (hcompat 7 h7 p hp))
                (mod_ne_zero_of_not_dvd (hcompat 13 h13 p hp))
                (mod_ne_zero_of_not_dvd (hcompat 23 h23 p hp)))
            · exact Or.inr (by omega)
          · refine apply_list_ratio_bound (L := listBranchNoTwentyThree) (B := 73)
              (by decide) (by decide) (by decide)
              ratio_branch_no_twenty_three.1 ratio_branch_no_twenty_three.2
              (by simpa [listBranchNoTwentyThree] using hcard) ?_
            intro p hp
            have hne23 : p ≠ 23 := fun hEq => h23 (hEq ▸ hp)
            by_cases hle : p ≤ 73
            · have hmem := prime_mem_oddPrimesUpToSeventyThree
                (hprime p hp).1 (by have := (hprime p hp).2; omega) hle
              exact Or.inl (filter_branch_no_twenty_three p hmem (hprime p hp).2 hne23
                (mod_ne_zero_of_not_dvd (hcompat 5 h5 p hp))
                (mod_ne_zero_of_not_dvd (hcompat 7 h7 p hp))
                (mod_ne_zero_of_not_dvd (hcompat 13 h13 p hp)))
            · exact Or.inr (by omega)
        · refine apply_list_ratio_bound (L := listBranchNoThirteen) (B := 67)
            (by decide) (by decide) (by decide)
            ratio_branch_no_thirteen.1 ratio_branch_no_thirteen.2
            (by simpa [listBranchNoThirteen] using hcard) ?_
          intro p hp
          have hne13 : p ≠ 13 := fun hEq => h13 (hEq ▸ hp)
          by_cases hle : p ≤ 67
          · have hmem := prime_mem_oddPrimesUpToSeventyThree
              (hprime p hp).1 (by have := (hprime p hp).2; omega) (by omega)
            exact Or.inl (filter_branch_no_thirteen p hmem (hprime p hp).2 hne13 hle
              (mod_ne_zero_of_not_dvd (hcompat 5 h5 p hp))
              (mod_ne_zero_of_not_dvd (hcompat 7 h7 p hp)))
          · exact Or.inr (by omega)
      · refine apply_list_ratio_bound (L := listBranchNoSeven) (B := 53)
          (by decide) (by decide) (by decide)
          ratio_branch_no_seven.1 ratio_branch_no_seven.2
          (by simpa [listBranchNoSeven] using hcard) ?_
        intro p hp
        have hne7 : p ≠ 7 := fun hEq => h7 (hEq ▸ hp)
        by_cases hle : p ≤ 53
        · have hmem := prime_mem_oddPrimesUpToSeventyThree
            (hprime p hp).1 (by have := (hprime p hp).2; omega) (by omega)
          exact Or.inl (filter_branch_no_seven p hmem (hprime p hp).2 hne7 hle
            (mod_ne_zero_of_not_dvd (hcompat 5 h5 p hp)))
        · exact Or.inr (by omega)
    · refine apply_list_ratio_bound (L := listBranchNoFive) (B := 41)
        (by decide) (by decide) (by decide)
        ratio_branch_no_five.1 ratio_branch_no_five.2
        (by simpa [listBranchNoFive] using hcard) ?_
      intro p hp
      have hne5 : p ≠ 5 := fun hEq => h5 (hEq ▸ hp)
      by_cases hle : p ≤ 41
      · have hmem := prime_mem_oddPrimesUpToSeventyThree
          (hprime p hp).1 (by have := (hprime p hp).2; omega) (by omega)
        exact Or.inl (filter_branch_no_five p hmem (hprime p hp).2 hne5 hle)
      · exact Or.inr (by omega)
  linarith

/-- **Unconditional Eleven-Positive-Prime Lower Bound**:
Every distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1` has at least `11`
positive prime bases (`11 ≤ (posPrimes F).card`). -/
theorem distinctSignedPrimeLehmer_posPrimes_card_ge_eleven {F : Finset ℤ} {k : ℤ}
    (hL : IsDistinctSignedPrimeLehmer F k) (hk : k ≠ 1) :
    11 ≤ (posPrimes F).card := by
  classical
  by_contra hlt
  have hcard10 : (posPrimes F).card ≤ 10 := by omega
  have hodd := distinctSignedPrimeLehmer_odd_and_ge_three hL hk
  obtain ⟨hk_ge2, hk_ineq, hk_even, _⟩ := distinctSignedPrimeLehmer_index_ge_two hL hk
  have hA_prime : ∀ p ∈ posPrimes F, Nat.Prime p ∧ 3 ≤ p := by
    intro p hp
    have hpF := (mem_posPrimes_iff.mp hp).2
    have hpr : (p : ℤ).natAbs.Prime := hL.2.1 (p : ℤ) hpF
    have h3 := (hodd (p : ℤ) hpF).1
    simp only [Int.natAbs_natCast] at hpr h3
    exact ⟨hpr, h3⟩
  have hA_compat : ∀ p ∈ posPrimes F, ∀ q ∈ posPrimes F, ¬ (p ∣ (q - 1)) := by
    intro p hp q hq hd
    have hpF := (mem_posPrimes_iff.mp hp).2
    have hqF := (mem_posPrimes_iff.mp hq).2
    have hq1 : 1 ≤ q := le_trans (by decide) (hA_prime q hq).2
    have hd_int : ((p : ℤ).natAbs : ℤ) ∣ ((q : ℤ) - 1) := by
      rcases hd with ⟨c, hc⟩
      refine ⟨(c : ℤ), ?_⟩
      simp only [Int.natAbs_natCast]
      omega
    exact distinctSignedPrimeLehmer_not_dvd_sub_one hL hpF hqF hd_int
  have hPA_pos : 1 ≤ ∏ p ∈ posPrimes F, p :=
    finset_prod_ge_one (posPrimes F) (fun p => p) (fun p hp => by have := (hA_prime p hp).2; omega)
  have hQA_pos : 1 ≤ ∏ p ∈ posPrimes F, (p - 1) :=
    finset_prod_ge_one (posPrimes F) (fun p => p - 1) (fun p hp => by have := (hA_prime p hp).2; omega)
  have hQN_pos : 1 ≤ ∏ q ∈ negPrimes F, (q + 1) :=
    finset_prod_ge_one (negPrimes F) (fun q => q + 1) (fun _ _ => by omega)
  have hk_pos_bound : ∀ m : ℕ, (m : ℤ) ≤ k →
      m * (∏ p ∈ posPrimes F, (p - 1)) ≤ ∏ p ∈ posPrimes F, p := by
    intro m hm
    have hm_ineq : (m : ℤ) * (absShiftProd F : ℤ) ≤ (absBaseProd F : ℤ) + 1 := by
      have hnonneg : (0 : ℤ) ≤ (absShiftProd F : ℤ) := Nat.cast_nonneg _
      exact le_trans (mul_le_mul_of_nonneg_right hm hnonneg) hk_ineq
    rcases (negPrimes F).eq_empty_or_nonempty with hN_emp | hN_ne
    · have hev : Even (negPrimes F).card := by
        rw [hN_emp, Finset.card_empty]
        exact ⟨0, rfl⟩
      have heq_ev := hk_even hev
      have hm_lt : (m : ℤ) * (absShiftProd F : ℤ) ≤ (absBaseProd F : ℤ) - 1 := by
        have hnonneg : (0 : ℤ) ≤ (absShiftProd F : ℤ) := Nat.cast_nonneg _
        linarith [mul_le_mul_of_nonneg_right hm hnonneg]
      have hBase_eq : absBaseProd F = ∏ p ∈ posPrimes F, p := by
        unfold absBaseProd; simp [hN_emp]
      have hShift_eq : absShiftProd F = ∏ p ∈ posPrimes F, (p - 1) := by
        unfold absShiftProd; simp [hN_emp]
      rw [hBase_eq, hShift_eq] at hm_lt
      omega
    · have hPN_lt : (∏ q ∈ negPrimes F, q) + 1 ≤ ∏ q ∈ negPrimes F, (q + 1) :=
        finset_prod_lt_prod_succ hN_ne
      have hnat_ineq : m * absShiftProd F ≤ absBaseProd F + 1 := by exact_mod_cast hm_ineq
      have hBase_le : absBaseProd F + 1 ≤
          (∏ p ∈ posPrimes F, p) * (∏ q ∈ negPrimes F, (q + 1)) := by
        unfold absBaseProd
        have hd : 1 ≤ (∏ q ∈ negPrimes F, (q + 1)) - (∏ q ∈ negPrimes F, q) := by omega
        have hsplit : (∏ q ∈ negPrimes F, q) +
            ((∏ q ∈ negPrimes F, (q + 1)) - (∏ q ∈ negPrimes F, q)) =
            ∏ q ∈ negPrimes F, (q + 1) := by omega
        calc (∏ p ∈ posPrimes F, p) * (∏ q ∈ negPrimes F, q) + 1
            ≤ (∏ p ∈ posPrimes F, p) * (∏ q ∈ negPrimes F, q) +
                (∏ p ∈ posPrimes F, p) *
                  ((∏ q ∈ negPrimes F, (q + 1)) - (∏ q ∈ negPrimes F, q)) :=
              Nat.add_le_add_left (Nat.mul_pos hPA_pos hd) _
          _ = (∏ p ∈ posPrimes F, p) * ((∏ q ∈ negPrimes F, q) +
                ((∏ q ∈ negPrimes F, (q + 1)) - (∏ q ∈ negPrimes F, q))) := by ring
          _ = (∏ p ∈ posPrimes F, p) * (∏ q ∈ negPrimes F, (q + 1)) := by rw [hsplit]
      have hmul_le : (m * (∏ p ∈ posPrimes F, (p - 1))) * (∏ q ∈ negPrimes F, (q + 1)) ≤
          (∏ p ∈ posPrimes F, p) * (∏ q ∈ negPrimes F, (q + 1)) := by
        calc (m * (∏ p ∈ posPrimes F, (p - 1))) * (∏ q ∈ negPrimes F, (q + 1))
            = m * absShiftProd F := by unfold absShiftProd; ring
          _ ≤ absBaseProd F + 1 := hnat_ineq
          _ ≤ (∏ p ∈ posPrimes F, p) * (∏ q ∈ negPrimes F, (q + 1)) := hBase_le
      exact Nat.le_of_mul_le_mul_right hmul_le hQN_pos
  by_cases h3_pos : (3 : ℤ) ∈ F <;> by_cases h3_neg : (-3 : ℤ) ∈ F
  · -- Case 1: Both +3 ∈ F and -3 ∈ F
    have hmod3 := distinctSignedPrimeLehmer_mod_three_dichotomy hL hk (Or.inl h3_pos)
    have h3A : 3 ∈ posPrimes F := mem_posPrimes_iff.mpr ⟨by decide, h3_pos⟩
    have h3N : 3 ∈ negPrimes F := mem_negPrimes_iff.mpr ⟨by decide, h3_neg⟩
    have hcardA' : ((posPrimes F).erase 3).card ≤ 9 := by
      have hc : ((posPrimes F).erase 3).card + 1 = (posPrimes F).card :=
        Finset.card_erase_add_one h3A
      omega
    have hratioA' :
        18 * (∏ p ∈ (posPrimes F).erase 3, p) ≤
          31 * (∏ p ∈ (posPrimes F).erase 3, (p - 1)) := by
      refine apply_list_ratio_bound (L := listBranchModThreeTwo) (B := 59)
        (by decide) (by decide) (by decide)
        ratio_branch_mod_three_two.1 ratio_branch_mod_three_two.2
        (by simpa [listBranchModThreeTwo] using hcardA') ?_
      intro p hp
      obtain ⟨hp_ne3, hpA⟩ := Finset.mem_erase.mp hp
      obtain ⟨hp_pr, hp_ge3⟩ := hA_prime p hpA
      have hp_ne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp_pr (by norm_num)
      have hp_ge5 : 5 ≤ p := by omega
      have hpF := (mem_posPrimes_iff.mp hpA).2
      have hmod_p : (p : ℤ) % 3 = 2 :=
        (hmod3.1 (p : ℤ) hpF (by simp [hp_ne3])).1
      have hp_mod3 : p % 3 = 2 := by omega
      by_cases hle : p ≤ 59
      · have hmem := prime_mem_oddPrimesUpToSeventyThree hp_pr hp_ge3 (by omega)
        exact Or.inl (filter_mod_three_two_le_fifty_nine p hmem hp_ge5 hle hp_mod3)
      · exact Or.inr (by omega)
    have h9_lt_16 :
        9 * (∏ p ∈ (posPrimes F).erase 3, p) + 1 <
          16 * (∏ p ∈ (posPrimes F).erase 3, (p - 1)) := by
      rcases ((posPrimes F).erase 3).eq_empty_or_nonempty with hA'_emp | ⟨p₀, hp₀⟩
      · rw [hA'_emp]; norm_num
      · have hp₀_A : p₀ ∈ posPrimes F := Finset.mem_of_mem_erase hp₀
        have hp₀_ne3 : p₀ ≠ 3 := (Finset.mem_erase.mp hp₀).1
        obtain ⟨hp₀_pr, hp₀_ge3⟩ := hA_prime p₀ hp₀_A
        have hp₀_ne4 : p₀ ≠ 4 := fun h4 => by subst h4; exact absurd hp₀_pr (by norm_num)
        have hp₀_ge5 : 5 ≤ p₀ := by omega
        have hdvd_QA' : (p₀ - 1) ∣ ∏ p ∈ (posPrimes F).erase 3, (p - 1) :=
          Finset.dvd_prod_of_mem (fun p => p - 1) hp₀
        have hQA'_pos : 1 ≤ ∏ p ∈ (posPrimes F).erase 3, (p - 1) :=
          finset_prod_ge_one ((posPrimes F).erase 3) (fun p => p - 1) fun p hp => by
            have := (hA_prime p (Finset.mem_of_mem_erase hp)).2; omega
        have hQA'_ge4 : 4 ≤ ∏ p ∈ (posPrimes F).erase 3, (p - 1) :=
          le_trans (by omega : 4 ≤ p₀ - 1) (Nat.le_of_dvd (by omega) hdvd_QA')
        linarith
    have hPN'_le :
        (∏ q ∈ (negPrimes F).erase 3, q) ≤ ∏ q ∈ (negPrimes F).erase 3, (q + 1) :=
      finset_prod_le_prod_succ ((negPrimes F).erase 3)
    have hQN'_pos : 1 ≤ ∏ q ∈ (negPrimes F).erase 3, (q + 1) :=
      finset_prod_ge_one ((negPrimes F).erase 3) (fun q => q + 1) (fun _ _ => by omega)
    have hBase_eq : absBaseProd F =
        9 * (∏ p ∈ (posPrimes F).erase 3, p) * (∏ q ∈ (negPrimes F).erase 3, q) := by
      unfold absBaseProd
      rw [← Finset.mul_prod_erase (posPrimes F) (fun p => p) h3A,
          ← Finset.mul_prod_erase (negPrimes F) (fun q => q) h3N]
      ring
    have hShift_eq : absShiftProd F =
        8 * (∏ p ∈ (posPrimes F).erase 3, (p - 1)) * (∏ q ∈ (negPrimes F).erase 3, (q + 1)) := by
      unfold absShiftProd
      rw [← Finset.mul_prod_erase (posPrimes F) (fun p => p - 1) h3A,
          ← Finset.mul_prod_erase (negPrimes F) (fun q => q + 1) h3N]
      ring
    have h2_ineq : 2 * absShiftProd F ≤ absBaseProd F + 1 := by
      have hnonneg : (0 : ℤ) ≤ (absShiftProd F : ℤ) := Nat.cast_nonneg _
      have h2z : (2 : ℤ) * (absShiftProd F : ℤ) ≤ (absBaseProd F : ℤ) + 1 :=
        le_trans (mul_le_mul_of_nonneg_right hk_ge2 hnonneg) hk_ineq
      exact_mod_cast h2z
    have hlt_strict : absBaseProd F + 1 < 2 * absShiftProd F := by
      rw [hBase_eq, hShift_eq]
      calc 9 * (∏ p ∈ (posPrimes F).erase 3, p) * (∏ q ∈ (negPrimes F).erase 3, q) + 1
          ≤ 9 * (∏ p ∈ (posPrimes F).erase 3, p) * (∏ q ∈ (negPrimes F).erase 3, (q + 1)) +
              (∏ q ∈ (negPrimes F).erase 3, (q + 1)) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hPN'_le) hQN'_pos
        _ = (9 * (∏ p ∈ (posPrimes F).erase 3, p) + 1) *
              (∏ q ∈ (negPrimes F).erase 3, (q + 1)) := by ring
        _ < (16 * (∏ p ∈ (posPrimes F).erase 3, (p - 1))) *
              (∏ q ∈ (negPrimes F).erase 3, (q + 1)) :=
            Nat.mul_lt_mul_of_pos_right h9_lt_16 hQN'_pos
        _ = 2 * (8 * (∏ p ∈ (posPrimes F).erase 3, (p - 1)) *
              (∏ q ∈ (negPrimes F).erase 3, (q + 1))) := by ring
    linarith
  · -- Case 2: +3 ∈ F and -3 ∉ F → 4 ≤ k
    have hmod3 := distinctSignedPrimeLehmer_mod_three_dichotomy hL hk (Or.inl h3_pos)
    have hk4 : 4 ≤ k := (hmod3.2.1 ⟨fun _ => h3_neg, fun _ => h3_pos⟩).2
    have h4_le : 4 * (∏ p ∈ posPrimes F, (p - 1)) ≤ ∏ p ∈ posPrimes F, p :=
      hk_pos_bound 4 (by exact_mod_cast hk4)
    have hratio : 2 * (∏ p ∈ posPrimes F, p) ≤ 7 * (∏ p ∈ posPrimes F, (p - 1)) := by
      refine apply_list_ratio_bound (L := listBranchGeThree) (B := 31)
        (by decide) (by decide) (by decide)
        ratio_branch_ge_three.1 ratio_branch_ge_three.2
        (by simpa [listBranchGeThree] using hcard10) ?_
      intro p hp
      by_cases hle : p ≤ 31
      · have hmem := prime_mem_oddPrimesUpToSeventyThree (hA_prime p hp).1 (hA_prime p hp).2 (by omega)
        exact Or.inl (filter_odd_primes_le_thirty_one p hmem hle)
      · exact Or.inr (by omega)
    linarith
  · -- Case 3: +3 ∉ F and -3 ∈ F → 4 ≤ k
    have hmod3 := distinctSignedPrimeLehmer_mod_three_dichotomy hL hk (Or.inr h3_neg)
    have hk4 : 4 ≤ k :=
      (hmod3.2.1 ⟨fun hp3 => False.elim (h3_pos hp3), fun hn3 => False.elim (hn3 h3_neg)⟩).2
    have h4_le : 4 * (∏ p ∈ posPrimes F, (p - 1)) ≤ ∏ p ∈ posPrimes F, p :=
      hk_pos_bound 4 (by exact_mod_cast hk4)
    have hratio : 2 * (∏ p ∈ posPrimes F, p) ≤ 7 * (∏ p ∈ posPrimes F, (p - 1)) := by
      refine apply_list_ratio_bound (L := listBranchGeThree) (B := 31)
        (by decide) (by decide) (by decide)
        ratio_branch_ge_three.1 ratio_branch_ge_three.2
        (by simpa [listBranchGeThree] using hcard10) ?_
      intro p hp
      by_cases hle : p ≤ 31
      · have hmem := prime_mem_oddPrimesUpToSeventyThree (hA_prime p hp).1 (hA_prime p hp).2 (by omega)
        exact Or.inl (filter_odd_primes_le_thirty_one p hmem hle)
      · exact Or.inr (by omega)
    linarith
  · -- Case 4: +3 ∉ F and -3 ∉ F → all p ∈ posPrimes F are primes ≥ 5, and 2 * QA ≤ PA
    have h2_le : 2 * (∏ p ∈ posPrimes F, (p - 1)) ≤ ∏ p ∈ posPrimes F, p :=
      hk_pos_bound 2 (by exact_mod_cast hk_ge2)
    have hA_ge5 : ∀ p ∈ posPrimes F, Nat.Prime p ∧ 5 ≤ p := by
      intro p hp
      obtain ⟨hp_pr, hp_ge3⟩ := hA_prime p hp
      have hp_ne3 : p ≠ 3 := by
        intro hEq; subst hEq
        exact h3_pos (mem_posPrimes_iff.mp hp).2
      have hp_ne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp_pr (by norm_num)
      exact ⟨hp_pr, by omega⟩
    have hlt2 := c_compatible_primes_ge_five_card_le_ten_euler_lt_two hcard10 hA_ge5 hA_compat
    linarith

/-- **Unconditional Eleven-Factor Lower Bound for Signed-Prime `k`-Lehmer Factorizations**:
Every distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1` satisfies
`11 ≤ F.card`. -/
theorem distinctSignedPrimeLehmer_card_ge_eleven {F : Finset ℤ} {k : ℤ}
    (hL : IsDistinctSignedPrimeLehmer F k) (hk : k ≠ 1) :
    11 ≤ F.card := by
  have hodd := distinctSignedPrimeLehmer_odd_and_ge_three hL hk
  have hno0 : ∀ x ∈ F, x ≠ 0 := fun x hx => by have := (hodd x hx).1; omega
  have hcard := (signed_partition_card_and_prods hno0).1
  have h11 := distinctSignedPrimeLehmer_posPrimes_card_ge_eleven hL hk
  omega

/-- **Twelve-Factor Lower Bound for Genuinely Signed `k`-Lehmer Factorizations**:
If a distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1` contains at least one
negative prime (`∃ x ∈ F, x < 0`), then `12 ≤ F.card`. -/
theorem distinctSignedPrimeLehmer_card_ge_twelve_of_neg {F : Finset ℤ} {k : ℤ}
    (hL : IsDistinctSignedPrimeLehmer F k) (hk : k ≠ 1)
    (hneg : ∃ x ∈ F, x < 0) :
    12 ≤ F.card := by
  have hodd := distinctSignedPrimeLehmer_odd_and_ge_three hL hk
  have hno0 : ∀ x ∈ F, x ≠ 0 := fun x hx => by have := (hodd x hx).1; omega
  have hcard := (signed_partition_card_and_prods hno0).1
  have h11 := distinctSignedPrimeLehmer_posPrimes_card_ge_eleven hL hk
  rcases hneg with ⟨x₀, hx₀, hx₀_neg⟩
  have hmem_neg : x₀.natAbs ∈ negPrimes F := by
    have hEq : -(x₀.natAbs : ℤ) = x₀ := by omega
    exact mem_negPrimes_iff.mpr ⟨by omega, by rwa [hEq]⟩
  have hneg_pos : 1 ≤ (negPrimes F).card := Finset.card_pos.mpr ⟨x₀.natAbs, hmem_neg⟩
  omega

/-- **Eleven-Factor Lower Bound for Classical Lehmer Numbers**:
Every Lehmer number `n` has at least `11` distinct prime factors (`11 ≤ n.primeFactors.card`). -/
theorem isLehmerNumber_primeFactors_card_ge_eleven {n : ℕ} (hn : IsLehmerNumber n) :
    11 ≤ n.primeFactors.card := by
  obtain ⟨F, k, hk_ge2, hcard, _, hL⟩ := exists_distinctSignedPrimeLehmer_of_isLehmerNumber hn
  have h11 := distinctSignedPrimeLehmer_card_ge_eleven hL (by omega)
  omega

private def elevenPrimeCompatibilityBarrierList : List ℕ :=
  [5, 7, 13, 17, 19, 23, 37, 59, 67, 73, 83]

/-- Explicit `11`-prime witness demonstrating the exact Euler-ratio ceiling of pairwise
C-compatibility without `2` or `3`: `{5, 7, 13, 17, 19, 23, 37, 59, 67, 73, 83}`. -/
def elevenPrimeCompatibilityBarrierSet : Finset ℕ :=
  elevenPrimeCompatibilityBarrierList.toFinset

private theorem barrier_list_nodup : elevenPrimeCompatibilityBarrierList.Nodup := by
  decide

private theorem barrier_list_mod_compat :
    ∀ p ∈ elevenPrimeCompatibilityBarrierList,
      ∀ q ∈ elevenPrimeCompatibilityBarrierList, (q - 1) % p ≠ 0 := by
  decide

/-- **Sharpness Obstruction for Pairwise C-Compatibility and Mod-3 Euler Bounds**:
The `11`-element set `elevenPrimeCompatibilityBarrierSet` consists solely of primes `≥ 5`, is
pairwise C-compatible (`∀ p, q ∈ S, ¬ (p ∣ q - 1)`), and strictly exceeds Euler ratio `2`
(`2 * ∏ p ∈ S, (p - 1) < ∏ p ∈ S, p`). Thus `11` is the exact sharp limit of any lower-bound
argument using only pairwise C-compatibility, the mod-3 Lieuwens dichotomy, and Euler-product
monotonicity. -/
theorem pairwise_c_compatible_euler_barrier_eleven :
    elevenPrimeCompatibilityBarrierSet.card = 11 ∧
      (∀ p ∈ elevenPrimeCompatibilityBarrierSet, Nat.Prime p ∧ 5 ≤ p) ∧
      (∀ p ∈ elevenPrimeCompatibilityBarrierSet,
        ∀ q ∈ elevenPrimeCompatibilityBarrierSet, ¬ (p ∣ (q - 1))) ∧
      2 * (∏ p ∈ elevenPrimeCompatibilityBarrierSet, (p - 1)) <
        ∏ p ∈ elevenPrimeCompatibilityBarrierSet, p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [elevenPrimeCompatibilityBarrierSet, List.toFinset_card_of_nodup barrier_list_nodup]
    rfl
  · intro p hp
    rw [elevenPrimeCompatibilityBarrierSet, List.mem_toFinset] at hp
    simp only [elevenPrimeCompatibilityBarrierList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro p hp q hq hd
    rw [elevenPrimeCompatibilityBarrierSet, List.mem_toFinset] at hp hq
    exact barrier_list_mod_compat p hp q hq (Nat.mod_eq_zero_of_dvd hd)
  · rw [elevenPrimeCompatibilityBarrierSet,
        List.prod_toFinset (fun p => p - 1) barrier_list_nodup,
        List.prod_toFinset (fun p => p) barrier_list_nodup]
    simp only [elevenPrimeCompatibilityBarrierList,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    norm_num

end TruthMines.LehmerTotientSignedSpoofs
