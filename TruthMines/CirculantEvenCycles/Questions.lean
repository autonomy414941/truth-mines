import TruthMines.Frontier
import TruthMines.CirculantEvenCycles.MainTheorems

/-!
# Named Questions and Frontier for Circulant Even Cycle Decompositions

Registers the settled theorems resolving the complete `r = 1` case of Conjecture 5 of
Alex Diko and Ján Mazák, "Even cycle decompositions of small regular graphs"
(`arXiv:2611.41240v1`, November 2026), the universal support-8 bound for invertible 4-regular
circulants, and the `4r`-regular invertible and prime-order rotation-merging theorems, together
with two open follow-up questions in the same direction.
-/

set_option autoImplicit false

namespace TruthMines.CirculantEvenCycles

/-! ## Settled questions -/

/-- **Complete `r = 1` case of Conjecture 5 of Diko and Mazák** (`arXiv:2611.41240v1`):
every connected simple 4-regular circulant graph `C_n(a, b)` of odd order is either `C_5(1, 2)`
(isomorphic to `K_5`, which has no ecd and ecd index `⊤`) or has `n ≥ 7` and ecd index `3`. -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "circulantFour_odd_complete_classification"]
def CirculantFourOddClassification : Prop :=
  ∀ (n a b : ℕ) [NeZero n],
    Odd n → 0 < a → a < b → 2 * b < n →
    (circulantFour n a b).Connected →
    (n = 5 ∧ a = 1 ∧ b = 2 ∧ ecdIndex (circulantFour n a b) = ⊤) ∨
    (7 ≤ n ∧ ecdIndex (circulantFour n a b) = (3 : ℕ))

theorem circulantFourOddClassification_proved : CirculantFourOddClassification :=
  fun _ _ _ _ hodd ha hab hb hconn =>
    circulantFour_odd_complete_classification hodd ha hab hb hconn

/-- **Universal third-class support bound for invertible 4-regular odd-order circulants**
(extending the 3-ecd and index-3 conclusion of Theorem 19 of `arXiv:2611.41240v1` to all
invertible pairs of either parity, with support bound `8` in general and `4` in the same-parity
case via `rectOneColoring`): every connected simple 4-regular circulant `C_n(a, b)` of odd order
`n ≥ 7` with `Coprime a n` and `Coprime b n` admits a 3-ecd colouring whose third colour class
has vertex support of cardinality at most `8`. -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "circulantFour_invertible_hasThreeEcd_support_le_eight"]
def CirculantFourInvertibleSupportEight : Prop :=
  ∀ (n a b : ℕ) [NeZero n],
    Odd n → 7 ≤ n → 0 < a → a < b → 2 * b < n →
    Nat.Coprime a n → Nat.Coprime b n →
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ 8

theorem circulantFourInvertibleSupportEight_proved : CirculantFourInvertibleSupportEight :=
  fun _ _ _ _ hodd hn ha hab hb hca hcb =>
    circulantFour_invertible_hasThreeEcd_support_le_eight hodd hn ha hab hb hca hcb

/-- **Invertible `4r`-regular circulant ecd index for large odd order** (combining Lemma 21
of `arXiv:2611.41240v1` with the universal support-8 theorem): every simple `4r`-regular
circulant of odd order `n ≥ 7` with `64 * (r - 1) < n` and all `2r` generators coprime to `n`
has ecd index `2r + 1`. -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "circulant_four_r_invertible_large_ecdIndex"]
def CirculantFourRInvertibleLargeEcdIndex : Prop :=
  ∀ (n r : ℕ) [NeZero n],
    1 ≤ r → Odd n → 7 ≤ n → 64 * (r - 1) < n →
    ∀ S : Finset ℕ, S.card = 2 * r →
    (∀ x ∈ S, 0 < x ∧ 2 * x < n ∧ Nat.Coprime x n) →
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

theorem circulantFourRInvertibleLargeEcdIndex_proved : CirculantFourRInvertibleLargeEcdIndex :=
  fun _ _ _ hr hodd hn hnr S hcard hbounds =>
    circulant_four_r_invertible_large_ecdIndex hr hodd hn hnr S hcard hbounds

/-- **Prime-order `4r`-regular circulant ecd index for `p > 64 * (r - 1)`**: every simple
`4r`-regular circulant of prime order `p ≥ 7` with `64 * (r - 1) < p` has ecd index `2r + 1`. -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "circulant_four_r_prime_large_ecdIndex"]
def CirculantFourRPrimeLargeEcdIndex : Prop :=
  ∀ (p r : ℕ) [NeZero p],
    1 ≤ r → Nat.Prime p → 7 ≤ p → 64 * (r - 1) < p →
    ∀ S : Finset ℕ, S.card = 2 * r →
    (∀ x ∈ S, 0 < x ∧ 2 * x < p) →
    ecdIndex (circulantGraph p (S.image (fun x : ℕ => (x : ZMod p)))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

theorem circulantFourRPrimeLargeEcdIndex_proved : CirculantFourRPrimeLargeEcdIndex :=
  fun _ _ _ hr hp hp7 hpr S hcard hbounds =>
    circulant_four_r_prime_large_ecdIndex hr hp hp7 hpr S hcard hbounds

/-! ## Open next questions in the vein -/

/-- **Full Conjecture 5 of Diko and Mazák for `r ≥ 2`** (`arXiv:2611.41240v1`, Section 8):
does every connected simple `4r`-regular circulant graph of odd order with `r ≥ 2` have
ecd index `2r + 1`? -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "Conjecture 5" "ecdIndex"]
def CirculantFourROddConjecture : Prop :=
  ∀ (n r : ℕ) [NeZero n],
    2 ≤ r → Odd n →
    ∀ S : Finset ℕ, S.card = 2 * r →
    (∀ x ∈ S, 0 < x ∧ 2 * x < n) →
    (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))).Connected →
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

/-- **Universal bounded third-class support for all connected 4-regular odd-order circulants**:
does there exist a universal constant `B : ℕ` such that every connected simple 4-regular
odd-order circulant `C_n(a, b)` with `7 ≤ n` (including non-invertible pairs) admits a 3-ecd
colouring whose third colour class has vertex support of cardinality at most `B`?
A positive answer would extend rotation merging (`circulant_four_r_paired_small_support_ecdIndex`)
to any odd-order `4r`-regular circulant whose generators can be paired into connected 4-regular
factors when `n > B^2 * (r - 1)`; note that full `r ≥ 2` Conjecture 5 also covers connected
`4r`-regular circulants whose individual generator pairs may be disconnected (for instance,
`C_15(3, 6)` is a disjoint union of three copies of `K_5`). -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "classSupport"]
def CirculantFourUniversalBoundedSupport : Prop :=
  ∃ B : ℕ, ∀ (n a b : ℕ) [NeZero n],
    Odd n → 7 ≤ n → 0 < a → a < b → 2 * b < n →
    (circulantFour n a b).Connected →
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ B

end TruthMines.CirculantEvenCycles
