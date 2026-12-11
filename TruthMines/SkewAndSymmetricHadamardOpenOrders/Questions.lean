import TruthMines.Frontier
import TruthMines.SkewAndSymmetricHadamardOpenOrders.Defs
import TruthMines.SkewAndSymmetricHadamardOpenOrders.YamadaKiyasuTransfer
import TruthMines.SkewAndSymmetricHadamardOpenOrders.SymmetrySpectraObstructions
import TruthMines.SkewAndSymmetricHadamardOpenOrders.SymmetricDesignObstruction

/-!
# Named Questions and Frontier for Open Skew-Hadamard, Symmetric Hadamard, and Conference Orders

This module registers for `#frontier` our pure-kernel Lean 4 theorems and open benchmark existence
questions for the smallest unresolved orders of skew-Hadamard matrices (`356 = 4 × 89`), symmetric
Hadamard matrices (`428 = 4 × 107` and the six open `q ≡ 5 (mod 8)` census orders
`4(q + 2) ∈ {6844, 7516, 8860, 9436, 9532, 9564}`), and symmetric conference matrices (`146`):

* **Open frontier questions**:
  - `SkewHadamardOrderThreeFiftySixExists`: existence of a skew-Hadamard matrix at the smallest
    unresolved order `356 = 4 × 89` (Đoković–Seberry census, May 2025).
  - `SymmetricHadamardOrderFourTwentyEightExists`: existence of a symmetric Hadamard matrix at the
    smallest unresolved order `428 = 4 × 107` (Đoković–Seberry census, May 2025).
  - `SymmetricConferenceOrderOneFortySixExists`: existence of a symmetric conference matrix at the
    smallest unresolved order after `66, 86, 106`, namely `146` (`145 = 5 × 29 = 12² + 1² = 9² + 8²`, satisfying the
    Belevitch sum-of-two-squares condition while remaining open).
* **Settled frontier theorems**:
  - `YamadaKiyasuSymmetricTransferTheorem`: general quaternary Yamada–Kiyasu symmetric transfer
    constructing a real symmetric Hadamard matrix of order `4(2n + 1) = 4(q + 2)` from any Yamada
    symmetric commuting pair `(M, N)` of order `n = (q + 1)/2` and any skew-Hadamard matrix of
    order `n + 1 = (q + 3)/2` (without requiring any involutive anti-automorphism), together with a
    kernel-checked order-`28` realization (`q = 5`).
  - `OpenConferenceOneFortySixSpectrumTheorem`: `ZMod ℓ` quadratic-nonresidue witness certificates
    eliminating `29` of the `33` odd primes `q ≤ 146` for `C(146)` (`d = 145`, leaving `{3, 5, 7, 73}`),
    forcing `(c, f) = (2, 0)` at `q = 73`, triviality of odd-prime orbit centralizers, and `ℓ = 3`
    as the unique odd normalizer prime dividing `72`.
  - `OpenSkewThreeFiftySixSpectrumTheorem`: `ZMod ℓ` quadratic-nonresidue witness certificates
    eliminating `62` of the `70` odd primes `q ≤ 356` for `Skew H(356)` (`d = -355`, leaving
    `{3, 5, 7, 11, 17, 29, 59, 89}`), forcing `(c, f) = (4, 0)` at `q = 89` when `2f ≤ 354`, and
    `ℓ = 11` as the unique odd normalizer prime dividing `88`.
  - `OpenSymmetricFourTwentyEightSpectrumTheorem`: `ZMod ℓ` quadratic-nonresidue witness
    certificates eliminating `72` of the `81` odd primes `q ≤ 428` for `Sym H(428)` (`d = 428`,
    leaving `{3, 5, 7, 11, 13, 17, 53, 71, 107}`), forcing `(c, f) = (4, 0)` at `q = 107` when
    `f < 214`, and `ℓ = 53` as the unique odd normalizer prime dividing `106`.
  - `NoSymmetricOneOneDesignTheorem`: universal nonexistence of symmetric orthogonal designs
    `OD(4n; 1, 1, 4n - 2)` for every `n > 1` (`m ≤ 4` for all symmetric `OD(m; 1, 1, m - 2)`).
-/

set_option autoImplicit false

namespace TruthMines.SkewAndSymmetricHadamardOpenOrders

/-! ## Open frontier questions -/

/-- **Smallest Open Skew-Hadamard Order Question (`n = 356 = 4 × 89`):**
Does there exist a skew-Hadamard matrix of order `356 = 4 × 89`? -/
@[open_question, search_keys "skew-Hadamard matrix" "skew-Hadamard conjecture" "order 356" "4 * 89" "Dokovic Seberry"]
def SkewHadamardOrderThreeFiftySixExists : Prop :=
  ∃ H : Matrix (Fin 356) (Fin 356) ℤ, IsSkewHadamard 356 H

/-- **Smallest Open Symmetric Hadamard Order Question (`n = 428 = 4 × 107`):**
Does there exist a symmetric Hadamard matrix of order `428 = 4 × 107`? -/
@[open_question, search_keys "symmetric Hadamard matrix" "order 428" "4 * 107" "Dokovic Seberry"]
def SymmetricHadamardOrderFourTwentyEightExists : Prop :=
  ∃ H : Matrix (Fin 428) (Fin 428) ℤ, IsSymmetricHadamard 428 H

/-- **Open Symmetric Conference Matrix Order Question (`n = 146`):**
Does there exist a symmetric conference matrix of order `146` (`145 = 12² + 1² = 9² + 8²`)? -/
@[open_question, search_keys "symmetric conference matrix" "conference matrix of order 146" "order 146" "Belevitch conference matrix"]
def SymmetricConferenceOrderOneFortySixExists : Prop :=
  ∃ C : Matrix (Fin 146) (Fin 146) ℤ, IsSymmetricConference 146 C

/-! ## Settled frontier theorems -/

/-- **General Quaternary Yamada–Kiyasu Symmetric Transfer Theorem:**
Every Yamada symmetric commuting pair `(M, N)` of order `n` combined with any skew-Hadamard matrix
of order `n + 1` constructs a real symmetric Hadamard matrix of order `4 * (2 * n + 1)` via an
intermediate complex-symmetric quaternary Hadamard pair of order `4 * n + 2` and Turyn's symmetric
doubling, realized unconditionally at order `28` (`n = 3, q = 5`). -/
@[open_question, search_keys "Yamada-Kiyasu" "symmetric Hadamard matrix" "quaternary Hadamard matrix" "skew-Hadamard transfer" "Turyn doubling"]
def YamadaKiyasuSymmetricTransferTheorem : Prop :=
  (∀ (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℤ) (Hw : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
    IsYamadaPair n M N → IsSkewHadamard (n + 1) Hw →
    ∃ H : Matrix (Fin (4 * (2 * n + 1))) (Fin (4 * (2 * n + 1))) ℤ,
      IsSymmetricHadamard (4 * (2 * n + 1)) H) ∧
  (∃ H : Matrix (Fin 28) (Fin 28) ℤ, IsSymmetricHadamard 28 H)

/-- Unconditional formal proof of `YamadaKiyasuSymmetricTransferTheorem`. -/
theorem yamadaKiyasuSymmetricTransferTheorem_proved :
    YamadaKiyasuSymmetricTransferTheorem :=
  ⟨fun _ _ _ _ hMN hHw => yamadaKiyasu_symmetric_transfer hMN hHw,
   yamadaKiyasu_order_twenty_eight_exists⟩

/-- **Odd-Prime Congruence Spectrum and Sylow-Normalizer Obstructions for `C(146)`:**
Eliminates `29` odd primes `q ≤ 146` via `ZMod ℓ` quadratic-nonresidue determinant obstructions for
`d = 145` (leaving `{3, 5, 7, 73}` under the orbit-count split bound `f ≤ c`), forces
`(c, f) = (2, 0)` at `q = 73`, forbids nontrivial odd-prime orbit centralizers on `2` orbits, and
restricts odd normalizer primes dividing `72` to `ℓ = 3`. -/
@[open_question, search_keys "symmetric conference matrix" "order 146" "automorphism group" "quadratic nonresidue obstruction"]
def OpenConferenceOneFortySixSpectrumTheorem : Prop :=
  (conferenceWitnesses.length = 29 ∧
    ∀ p ∈ conferenceWitnesses,
      Nat.Prime p.1 ∧ p.1 % 2 = 1 ∧ Nat.Prime p.2 ∧ p.2 % 2 = 1 ∧ p.1 ∣ (p.2 - 1) ∧
      ∀ (c : ℕ) (A : Matrix (Fin c) (Fin c) (ZMod p.2)),
        A * A = ((145 : ℤ) : ZMod p.2) • (1 : Matrix (Fin c) (Fin c) (ZMod p.2)) → Even c) ∧
  ((List.range 147).all (fun q =>
    !(isPrimeFast q && (q % 2 == 1)) ||
    (conferenceWitnesses.any (fun p => p.1 == q) && !(isAdmissiblePrimeSplit 146 false q)) ||
    (q ∈ conferenceSurvivors && isAdmissiblePrimeSplit 146 false q)) = true) ∧
  (∀ c f : ℕ, 1 ≤ c → Even c → f + c * 73 = 146 → c = 2 ∧ f = 0) ∧
  (∀ (ℓ : ℕ) (τ_orb : Equiv.Perm (Fin 2)), ℓ % 2 = 1 → τ_orb ^ ℓ = 1 → τ_orb = 1) ∧
  (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ (73 - 1) → ℓ % 2 = 1 → ℓ = 3)

/-- Unconditional formal proof of `OpenConferenceOneFortySixSpectrumTheorem`. -/
theorem openConferenceOneFortySixSpectrumTheorem_proved :
    OpenConferenceOneFortySixSpectrumTheorem := by
  refine ⟨⟨conference_witnesses_valid.1, ?_⟩, conference_spectrum_complete,
    fun _ _ hc he hs => conference_seventy_three_forced_two_cycles hc he hs,
    fun _ τ ho hord => no_odd_prime_centralizer_two_orbits ho τ hord,
    fun _ hp hd ho => (normalizer_prime_dvd_pred hp hd).1 rfl ho⟩
  intro p hp
  have hw : isNonresidueWitness 145 p.1 p.2 = true :=
    (List.all_eq_true.mp conference_witnesses_valid.2) p hp
  rcases isNonresidueWitness_sound hw with ⟨hq, hqodd, hℓ, hℓodd, hdvd, hnr⟩
  exact ⟨hq, hqodd, hℓ, hℓodd, hdvd,
    fun _ A hsq => even_cycle_count_of_comm_sq_zmod hℓ hℓodd A hsq hnr⟩

/-- **Odd-Prime Congruence Spectrum and Sylow-Normalizer Obstructions for `Skew H(356)`:**
Eliminates `62` odd primes `q ≤ 356` via `ZMod ℓ` quadratic-nonresidue determinant obstructions for
`d = -355` (leaving `{3, 5, 7, 11, 17, 29, 59, 89}`), forces `(c, f) = (4, 0)` at `q = 89` when
`2f ≤ 354`, and restricts odd normalizer primes dividing `88` to `ℓ = 11`. -/
@[open_question, search_keys "skew-Hadamard matrix" "order 356" "automorphism group" "Sylow normalizer" "quadratic nonresidue"]
def OpenSkewThreeFiftySixSpectrumTheorem : Prop :=
  (skewWitnesses.length = 62 ∧
    ∀ p ∈ skewWitnesses,
      Nat.Prime p.1 ∧ p.1 % 2 = 1 ∧ Nat.Prime p.2 ∧ p.2 % 2 = 1 ∧ p.1 ∣ (p.2 - 1) ∧
      ∀ (c : ℕ) (A : Matrix (Fin c) (Fin c) (ZMod p.2)),
        A * A = ((-355 : ℤ) : ZMod p.2) • (1 : Matrix (Fin c) (Fin c) (ZMod p.2)) → Even c) ∧
  ((List.range 357).all (fun q =>
    !(isPrimeFast q && (q % 2 == 1)) ||
    (skewWitnesses.any (fun p => p.1 == q) && !(isAdmissiblePrimeSplit 356 true q)) ||
    (q ∈ skewSurvivors && isAdmissiblePrimeSplit 356 true q)) = true) ∧
  (∀ c f : ℕ, Even c → 2 * f ≤ 354 → f + c * 89 = 356 → c = 4 ∧ f = 0) ∧
  (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ (89 - 1) → ℓ % 2 = 1 → ℓ = 11)

/-- Unconditional formal proof of `OpenSkewThreeFiftySixSpectrumTheorem`. -/
theorem openSkewThreeFiftySixSpectrumTheorem_proved :
    OpenSkewThreeFiftySixSpectrumTheorem := by
  refine ⟨⟨skew_witnesses_valid.1, ?_⟩, skew_spectrum_complete,
    fun _ _ he hf hs => skew_eighty_nine_forced_four_cycles he hf hs,
    fun _ hp hd ho => (normalizer_prime_dvd_pred hp hd).2.1 rfl ho⟩
  intro p hp
  have hw : isNonresidueWitness (-355) p.1 p.2 = true :=
    (List.all_eq_true.mp skew_witnesses_valid.2) p hp
  rcases isNonresidueWitness_sound hw with ⟨hq, hqodd, hℓ, hℓodd, hdvd, hnr⟩
  exact ⟨hq, hqodd, hℓ, hℓodd, hdvd,
    fun _ A hsq => even_cycle_count_of_comm_sq_zmod hℓ hℓodd A hsq hnr⟩

/-- **Odd-Prime Congruence Spectrum and Sylow-Normalizer Obstructions for `Sym H(428)`:**
Eliminates `72` odd primes `q ≤ 428` via `ZMod ℓ` quadratic-nonresidue determinant obstructions for
`d = 428` (leaving `{3, 5, 7, 11, 13, 17, 53, 71, 107}`), forces `(c, f) = (4, 0)` at `q = 107`
when `f < 214`, and restricts odd normalizer primes dividing `106` to `ℓ = 53`. -/
@[open_question, search_keys "symmetric Hadamard matrix" "order 428" "automorphism group" "Sylow normalizer" "quadratic nonresidue"]
def OpenSymmetricFourTwentyEightSpectrumTheorem : Prop :=
  (symWitnesses.length = 72 ∧
    ∀ p ∈ symWitnesses,
      Nat.Prime p.1 ∧ p.1 % 2 = 1 ∧ Nat.Prime p.2 ∧ p.2 % 2 = 1 ∧ p.1 ∣ (p.2 - 1) ∧
      ∀ (c : ℕ) (A : Matrix (Fin c) (Fin c) (ZMod p.2)),
        A * A = ((428 : ℤ) : ZMod p.2) • (1 : Matrix (Fin c) (Fin c) (ZMod p.2)) → Even c) ∧
  ((List.range 429).all (fun q =>
    !(isPrimeFast q && (q % 2 == 1)) ||
    (symWitnesses.any (fun p => p.1 == q) && !(isAdmissiblePrimeSplit 428 true q)) ||
    (q ∈ symSurvivors && isAdmissiblePrimeSplit 428 true q)) = true) ∧
  (∀ c f : ℕ, Even c → f < 214 → f + c * 107 = 428 → c = 4 ∧ f = 0) ∧
  (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ (107 - 1) → ℓ % 2 = 1 → ℓ = 53)

/-- Unconditional formal proof of `OpenSymmetricFourTwentyEightSpectrumTheorem`. -/
theorem openSymmetricFourTwentyEightSpectrumTheorem_proved :
    OpenSymmetricFourTwentyEightSpectrumTheorem := by
  refine ⟨⟨sym_witnesses_valid.1, ?_⟩, sym_spectrum_complete,
    fun _ _ he hf hs => sym_one_hundred_seven_forced_four_cycles he hf hs,
    fun _ hp hd ho => (normalizer_prime_dvd_pred hp hd).2.2 rfl ho⟩
  intro p hp
  have hw : isNonresidueWitness 428 p.1 p.2 = true :=
    (List.all_eq_true.mp sym_witnesses_valid.2) p hp
  rcases isNonresidueWitness_sound hw with ⟨hq, hqodd, hℓ, hℓodd, hdvd, hnr⟩
  exact ⟨hq, hqodd, hℓ, hℓodd, hdvd,
    fun _ A hsq => even_cycle_count_of_comm_sq_zmod hℓ hℓodd A hsq hnr⟩

/-- **Universal Nonexistence of Symmetric Orthogonal Designs `OD(4n; 1, 1, 4n - 2)` for `n > 1`:**
Every symmetric orthogonal design `OD(m; 1, 1, m - 2)` over `{0, 1, -1}` satisfies `m ≤ 4`; hence
no symmetric `OD(4n; 1, 1, 4n - 2)` exists for any `n > 1`. -/
@[open_question, search_keys "symmetric orthogonal design" "OD(4n; 1, 1, 4n-2)" "symmetric Hadamard matrix" "anticommuting signed permutations"]
def NoSymmetricOneOneDesignTheorem : Prop :=
  (∀ (m : ℕ) (P₁ P₂ N : Matrix (Fin m) (Fin m) ℤ),
    IsSymmetricOneOneDesign m P₁ P₂ N → m ≤ 4) ∧
  (∀ (n : ℕ) (P₁ P₂ N : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ),
    1 < n → ¬ IsSymmetricOneOneDesign (4 * n) P₁ P₂ N)

/-- Unconditional formal proof of `NoSymmetricOneOneDesignTheorem`. -/
theorem noSymmetricOneOneDesignTheorem_proved :
    NoSymmetricOneOneDesignTheorem :=
  ⟨fun _ _ _ _ hD => symmetric_one_one_design_order_le_four hD,
   fun _ _ _ _ hn => no_symmetric_one_one_design_of_one_lt hn⟩

end TruthMines.SkewAndSymmetricHadamardOpenOrders
