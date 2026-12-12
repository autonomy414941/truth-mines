import TruthMines.Frontier
import TruthMines.CirculantEvenCycles.MainTheorems
import TruthMines.CirculantEvenCycles.SingleSquareSupport

/-!
# Named Questions and Frontier for Circulant Even Cycle Decompositions

Registers the settled theorems resolving:
- the complete `r = 1` case of Conjecture 5 of Alex Diko and Ján Mazák,
  "Even cycle decompositions of small regular graphs" (`arXiv:2611.41240v1`, November 2026),
- the universal single-square third-class support theorem (`B = 4`, optimal for every odd-order
  4-regular graph) across all connected 4-regular odd-order circulants `C_n(a, b)` with `n ≥ 7`,
- the paired-connected `4r`-regular circulant ecd-index theorem for arbitrary composite odd orders
  `n > 16(r - 1)` without generator coprimality, and
- the sharpened invertible and prime-order `4r`-regular thresholds `n > 16(r - 1)`,
together with the remaining open `r ≥ 2` conjecture.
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

/-- **Universal bounded third-class support for all connected 4-regular odd-order circulants**
(settled with the sharp optimal bound `B = 4`): there exists a universal constant `B : ℕ`
(namely `B = 4`) such that every connected simple 4-regular odd-order circulant `C_n(a, b)`
with `7 ≤ n` (including non-invertible pairs) admits a 3-ecd colouring whose third colour class
has vertex support of cardinality at most `B`. -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "classSupport"]
def CirculantFourUniversalBoundedSupport : Prop :=
  ∃ B : ℕ, ∀ (n a b : ℕ) [NeZero n],
    Odd n → 7 ≤ n → 0 < a → a < b → 2 * b < n →
    (circulantFour n a b).Connected →
    ∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card ≤ B

theorem circulantFourUniversalBoundedSupport_proved : CirculantFourUniversalBoundedSupport :=
  ⟨4, fun _ _ _ _ hodd hn ha hab hb hconn =>
    circulantFour_odd_connected_hasThreeEcd_support_le_four hodd hn ha hab hb hconn⟩

/-- **Exact optimal single-square support `4` for all connected 4-regular odd-order circulants**:
every connected simple 4-regular odd-order circulant `C_n(a, b)` with `7 ≤ n` admits a local
3-ecd colouring whose third colour class has vertex support of cardinality equal to `4`, and no
local 3-ecd colouring of an odd-order 4-regular graph has a colour class of support strictly
less than `4`. -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "circulantFour_odd_connected_hasThreeEcd_support_eq_four"]
def CirculantFourUniversalExactSupportFour : Prop :=
  ∀ (n a b : ℕ) [NeZero n],
    Odd n → 7 ≤ n → 0 < a → a < b → 2 * b < n →
    (circulantFour n a b).Connected →
    (∃ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F ∧
      (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card = 4) ∧
    (∀ F : Sym2 (ZMod n) → Fin 6,
      IsKEcdColoring (circulantFour n a b) 3 F →
      4 ≤ (classSupport (circulantFour n a b) F (⟨2, by omega⟩ : Fin 3)).card)

theorem circulantFourUniversalExactSupportFour_proved : CirculantFourUniversalExactSupportFour :=
  fun _ _ _ _ hodd hn ha hab hb hconn =>
    circulantFour_odd_connected_hasThreeEcd_support_eq_four hodd hn ha hab hb hconn

/-- **Paired-connected `4r`-regular circulant ecd index for `n > 16(r - 1)`** (Conjecture 5 of
Diko and Mazák, `arXiv:2611.41240v1`, for arbitrary composite odd orders without generator
coprimality): every simple `4r`-regular circulant of odd order `n ≥ 7` with `16 * (r - 1) < n`
whose `2r` generators partition into `r` pairs generating connected 4-regular circulant factors
has ecd index `2r + 1`. -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "circulant_four_r_paired_connected_ecdIndex"]
def CirculantFourRPairedConnectedSixteenEcdIndex : Prop :=
  ∀ (n r : ℕ) [NeZero n],
    1 ≤ r → Odd n → 7 ≤ n → 16 * (r - 1) < n →
    ∀ a b : Fin r → ℕ,
    (∀ t : Fin r, 0 < a t ∧ a t < b t ∧ 2 * b t < n) →
    (∀ t₁ t₂ : Fin r, t₁ ≠ t₂ →
      a t₁ ≠ a t₂ ∧ a t₁ ≠ b t₂ ∧ b t₁ ≠ a t₂ ∧ b t₁ ≠ b t₂) →
    (∀ t : Fin r, (circulantFour n (a t) (b t)).Connected) →
    ecdIndex
      (circulantGraph n
        (Finset.univ.biUnion (fun t : Fin r =>
          ({(a t : ZMod n), (b t : ZMod n)} : Finset (ZMod n))))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

theorem circulantFourRPairedConnectedSixteenEcdIndex_proved :
    CirculantFourRPairedConnectedSixteenEcdIndex :=
  fun _ _ _ hr hodd hn hnr a b hbounds hdisj hconn =>
    circulant_four_r_paired_connected_ecdIndex hr hodd hn hnr a b hbounds hdisj hconn

/-- **Sharpened invertible `4r`-regular circulant ecd index for `n > 16(r - 1)`** (improving
both the `64(r - 1) < n` bound and Corollary 24's same-parity `36(r - 1) < n` bound of
`arXiv:2611.41240v1`): every simple `4r`-regular circulant of odd order `n ≥ 7` with
`16 * (r - 1) < n` and all `2r` generators coprime to `n` has ecd index `2r + 1`. -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "circulant_four_r_invertible_sixteen_ecdIndex"]
def CirculantFourRInvertibleSixteenEcdIndex : Prop :=
  ∀ (n r : ℕ) [NeZero n],
    1 ≤ r → Odd n → 7 ≤ n → 16 * (r - 1) < n →
    ∀ S : Finset ℕ, S.card = 2 * r →
    (∀ x ∈ S, 0 < x ∧ 2 * x < n ∧ Nat.Coprime x n) →
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

theorem circulantFourRInvertibleSixteenEcdIndex_proved : CirculantFourRInvertibleSixteenEcdIndex :=
  fun _ _ _ hr hodd hn hnr S hcard hbounds =>
    circulant_four_r_invertible_sixteen_ecdIndex hr hodd hn hnr S hcard hbounds

/-! ## Open next questions in the vein -/

/-- **Full Conjecture 5 of Diko and Mazák for `r ≥ 2`** (`arXiv:2611.41240v1`, Section 8):
does every connected simple `4r`-regular circulant graph of odd order with `r ≥ 2` have
ecd index `2r + 1`? The remaining open regimes after
`CirculantFourRPairedConnectedSixteenEcdIndex` are small odd orders `n ≤ 16(r - 1)` and
connected `4r`-regular circulants whose generators admit no partition into connected 4-regular
pairs without `K_5` components (for instance, generator sets containing `{n/5, 2n/5}` when
`5 ∣ n`). -/
@[open_question, search_keys "2611.41240" "even cycle decomposition circulant" "Conjecture 5" "ecdIndex"]
def CirculantFourROddConjecture : Prop :=
  ∀ (n r : ℕ) [NeZero n],
    2 ≤ r → Odd n →
    ∀ S : Finset ℕ, S.card = 2 * r →
    (∀ x ∈ S, 0 < x ∧ 2 * x < n) →
    (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))).Connected →
    ecdIndex (circulantGraph n (S.image (fun x : ℕ => (x : ZMod n)))) =
      ((2 * r + 1 : ℕ) : ℕ∞)

end TruthMines.CirculantEvenCycles
