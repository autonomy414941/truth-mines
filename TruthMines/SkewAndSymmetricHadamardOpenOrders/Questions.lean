import TruthMines.Frontier
import TruthMines.SkewAndSymmetricHadamardOpenOrders.Defs
import TruthMines.SkewAndSymmetricHadamardOpenOrders.YamadaKiyasuTransfer
import TruthMines.SkewAndSymmetricHadamardOpenOrders.SymmetrySpectraObstructions
import TruthMines.SkewAndSymmetricHadamardOpenOrders.SymmetricDesignObstruction

/-!
# Named Questions and Frontier for Symmetric Orthogonal Designs and Smallest Open Hadamard / Conference Orders

This module registers for `#frontier`:

* **Independently proved exact classification (`NoSymmetricOneOneDesignTheorem`)**:
  every symmetric orthogonal design `OD(m; 1, 1, m - 2)` over `{0, 1, -1}` satisfies `m ≤ 4`,
  exists for `m ≥ 1` if and only if `m = 2 ∨ m = 4`, and never exists for `OD(4n; 1, 1, 4n - 2)`
  when `n > 1`.
* **Current smallest open benchmark orders (December 2026 census, `arXiv:2612.12658`)**:
  - `SkewHadamardOrderFourHundredFourExists`: existence of a skew-Hadamard matrix at the smallest
    open order `404 = 4 × 101` (`arXiv:2612.12658`, Table 4; order `356` was settled by Russo and
    Vincent).
  - `SymmetricHadamardOrderFourTwentyEightExists`: existence of a symmetric Hadamard matrix at the
    smallest open order `428 = 4 × 107` (`arXiv:2612.12658`, Table 5).
  - `SymmetricConferenceOrderOneFortySixExists`: existence of a symmetric conference matrix at the
    smallest open order `146` (`145 = 5 × 29 = 12² + 1² = 9² + 8²`; `arXiv:2612.12658`, Table 3).
-/

set_option autoImplicit false

namespace TruthMines.SkewAndSymmetricHadamardOpenOrders

/-! ## Open frontier questions -/

/-- **Smallest Open Skew-Hadamard Order Question (`n = 404 = 4 × 101`):**
Does there exist a skew-Hadamard matrix of order `404 = 4 × 101`
(Đoković–Kotsireas–Kumar–Ó Catháin–Seberry census, `arXiv:2612.12658`, Table 4)? -/
@[open_question, search_keys "skew-Hadamard matrix" "skew-Hadamard conjecture" "order 404" "4 * 101" "2612.12658"]
def SkewHadamardOrderFourHundredFourExists : Prop :=
  ∃ H : Matrix (Fin 404) (Fin 404) ℤ, IsSkewHadamard 404 H

/-- **Smallest Open Symmetric Hadamard Order Question (`n = 428 = 4 × 107`):**
Does there exist a symmetric Hadamard matrix of order `428 = 4 × 107`
(Đoković–Kotsireas–Kumar–Ó Catháin–Seberry census, `arXiv:2612.12658`, Table 5)? -/
@[open_question, search_keys "symmetric Hadamard matrix" "order 428" "4 * 107" "2612.12658"]
def SymmetricHadamardOrderFourTwentyEightExists : Prop :=
  ∃ H : Matrix (Fin 428) (Fin 428) ℤ, IsSymmetricHadamard 428 H

/-- **Smallest Open Symmetric Conference Matrix Order Question (`n = 146`):**
Does there exist a symmetric conference matrix of order `146` (`145 = 12² + 1² = 9² + 8²`;
`arXiv:2612.12658`, Table 3)? -/
@[open_question, search_keys "symmetric conference matrix" "conference matrix of order 146" "order 146" "Belevitch conference matrix"]
def SymmetricConferenceOrderOneFortySixExists : Prop :=
  ∃ C : Matrix (Fin 146) (Fin 146) ℤ, IsSymmetricConference 146 C

/-! ## Settled frontier theorem -/

/-- **Exact Classification and Universal `n > 1` Nonexistence of Symmetric Orthogonal Designs
`OD(m; 1, 1, m - 2)`:**
1. Every symmetric orthogonal design `OD(m; 1, 1, m - 2)` over `{0, 1, -1}` satisfies `m ≤ 4`.
2. For every `m ≥ 1`, a symmetric `OD(m; 1, 1, m - 2)` exists if and only if `m = 2` or `m = 4`.
3. In particular, no symmetric `OD(4n; 1, 1, 4n - 2)` exists for any `n > 1`. -/
@[open_question, search_keys "symmetric orthogonal design" "OD(4n; 1, 1, 4n-2)" "OD(m; 1, 1, m-2)" "anticommuting signed permutations"]
def NoSymmetricOneOneDesignTheorem : Prop :=
  (∀ (m : ℕ) (P_first P_second N : Matrix (Fin m) (Fin m) ℤ),
    IsSymmetricOneOneDesign m P_first P_second N → m ≤ 4) ∧
  (∀ m : ℕ, 1 ≤ m →
    ((∃ P_first P_second N : Matrix (Fin m) (Fin m) ℤ,
      IsSymmetricOneOneDesign m P_first P_second N) ↔ (m = 2 ∨ m = 4))) ∧
  (∀ (n : ℕ) (P_first P_second N : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ),
    1 < n → ¬ IsSymmetricOneOneDesign (4 * n) P_first P_second N)

/-- Unconditional pure-kernel proof of `NoSymmetricOneOneDesignTheorem`. -/
theorem noSymmetricOneOneDesignTheorem_proved :
    NoSymmetricOneOneDesignTheorem :=
  ⟨fun _ _ _ _ hD => symmetric_one_one_design_order_le_four hD,
   fun _ hm => symmetric_one_one_design_exists_iff hm,
   fun _ _ _ _ hn => no_symmetric_one_one_design_of_one_lt hn⟩

end TruthMines.SkewAndSymmetricHadamardOpenOrders
