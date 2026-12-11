import TruthMines.Frontier
import TruthMines.ErdosTuranAdditiveBases.Core
import TruthMines.ErdosTuranAdditiveBases.ParityAndSidonLowerBounds
import TruthMines.ErdosTuranAdditiveBases.StrictBasisExtinction
import TruthMines.ErdosTuranAdditiveBases.BarriersAndModularRuzsa

/-!
# Named Questions and Frontier for the Erdős–Turán Conjecture on Additive Bases

The **Erdős–Turán conjecture on additive bases** (1941, *J. London Math. Soc.* 16, 212–215;
Erdős Problem #28) asserts that if `A : Set ℕ` is an asymptotic additive basis of order 2
(`∃ N₀, ∀ n ≥ N₀, 1 ≤ repCount A n`), then the ordered representation count
`repCount A n = #{a ≤ n : a ∈ A ∧ n - a ∈ A}` is unbounded (`∀ K, ∃ n, K < repCount A n`),
equivalently `limsup_{n → ∞} repCount A n = ∞`.

Despite decades of progress—including Dirac (1951) ruling out eventually constant `repCount`,
Lindström (1969) on Sidon upper bounds, Nathanson (2003/2004) on `ℤ`-bases and König-lemma
equivalences, Grekos–Haddad–Helou–Pihko (2003/2004) (`sup ≥ 6` for strict bases),
Borwein–Choi–Chu (2006) (`sup ≥ 8` for strict bases), Sándor (2008) (`liminf ≤ K - 2√K + 1`),
and Li–Zhang (2026, *Acta Arith.* 225.2) on `limsup > 3` under density `< 1` exceptional sets—the
full conjecture remains open even for `limsup repCount A n ≥ 4` unconditionally.

This module registers:
* four settled frontier theorems covering our unconditional `limsup repCount A n ≥ 3`, the
  pure-kernel strict-basis extinction `sup repCount A n ≥ 5` (`K ≤ 4`), the parity/Dirac
  non-constancy obstruction, and the three method barriers (`ℤ`-Sidon finite-window obstruction,
  modular CRT product lifting, and real alternating generating-function positivity barrier), and
* two open frontier questions: the full Erdős–Turán conjecture (`ErdosTuranAdditiveBasisConjecture`)
  and the next unconditional asymptotic threshold `limsup repCount A n ≥ 4`.
-/

set_option autoImplicit false

namespace TruthMines.ErdosTuranAdditiveBases

/-! ## Settled questions -/

/-- **Unconditional Asymptotic Lower Bound `limsup repCount A n ≥ 3`**:
Every asymptotic additive basis `A ⊆ ℕ` of order 2 satisfies `∀ M, ∃ n ≥ M, 3 ≤ repCount A n`,
proved unconditionally via `sidon_of_repCount_le_two` and Lindström's explicit Sidon bound on
`[0, k⁴]`. -/
@[open_question, search_keys "Erdos-Turan additive basis limsup 3" "asymptotic basis Sidon bound" "Lindstrom Sidon bound" "repCount >= 3"]
def ErdosTuranLimsupAtLeastThree : Prop :=
  ∀ A : Set ℕ, IsAsymptoticBasis2 A → ∀ M : ℕ, ∃ n ≥ M, 3 ≤ repCount A n

/-- Proof of `ErdosTuranLimsupAtLeastThree`. -/
theorem erdosTuranLimsupAtLeastThree_proved : ErdosTuranLimsupAtLeastThree :=
  limsup_repCount_ge_three

/-- **Pure-Kernel Strict-Basis Extinction for `K ≤ 4` (`sup repCount A n ≥ 5`)**:
No strict additive basis `A ⊆ ℕ` of order 2 (`∀ n, 1 ≤ repCount A n`) can satisfy
`∀ n, repCount A n ≤ K` for any `K ≤ 4`, certified by a verified DFS extinction tree on `{0, 1}`
characteristic prefixes up to length 57 (4,115 nodes for `K = 4`). -/
@[open_question, search_keys "strict additive basis" "Grekos Haddad Helou Pihko" "Borwein Choi Chu" "additive basis sup >= 5"]
def StrictBasisSupAtLeastFive : Prop :=
  ∀ A : Set ℕ, IsStrictBasis2 A → ∀ K : ℕ, K ≤ 4 → ¬ (∀ n : ℕ, repCount A n ≤ K)

/-- Proof of `StrictBasisSupAtLeastFive`. -/
theorem strictBasisSupAtLeastFive_proved : StrictBasisSupAtLeastFive :=
  fun A hStrict _ hK => no_strictBasis_le_four A hStrict hK

/-- **Non-Weakening Equivalence Between Asymptotic and Strict Bases**:
The Erdős–Turán conjecture holds for all asymptotic bases of order 2 if and only if it holds for
all strict bases of order 2 (`∀ n, 1 ≤ repCount A n`). -/
@[open_question, search_keys "Erdos-Turan strict basis equivalence" "asymptotic vs strict additive basis"]
def ErdosTuranStrictBasisEquivalence : Prop :=
  ErdosTuranAdditiveBasisConjecture ↔ ErdosTuranStrictBasisConjecture

/-- Proof of `ErdosTuranStrictBasisEquivalence`. -/
theorem erdosTuranStrictBasisEquivalence_proved : ErdosTuranStrictBasisEquivalence :=
  erdosTuran_iff_strictBasis

/-- **Three Method Barriers for the Erdős–Turán Conjecture**:
(1) Two-sided `ℤ`-Sidon finite-window covering (`exists_finite_sidon_covering_int`),
(2) Modular CRT product lifting (`modBasis_prod_lifting` from `modBasisSeven_bounds`), and
(3) Real alternating generating-function sign positivity for `K ≥ 3` (`gf_sign_barrier_positivity`). -/
@[open_question, search_keys "Erdos-Turan barriers" "Nathanson Z-basis" "Ruzsa modular basis" "generating function positivity barrier"]
def ErdosTuranThreeMethodBarriers : Prop :=
  (∀ L : List ℤ, ∃ F : Finset ℤ, IsFinsetSidonZ F ∧
    ∀ z ∈ L, 1 ≤ intRepCount F z ∧ intRepCount F z ≤ 2) ∧
  (∀ (m₁ m₂ K₁ K₂ : ℕ), Nat.Coprime m₁ m₂ → [NeZero m₁] → [NeZero m₂] →
    ∀ (A₁ : Finset (ZMod m₁)) (A₂ : Finset (ZMod m₂)),
      (∀ x, 1 ≤ modRepCount m₁ A₁ x ∧ modRepCount m₁ A₁ x ≤ K₁) →
      (∀ y, 1 ≤ modRepCount m₂ A₂ y ∧ modRepCount m₂ A₂ y ≤ K₂) →
      ∃ A : Finset (ZMod (m₁ * m₂)),
        ∀ z, 1 ≤ modRepCount (m₁ * m₂) A z ∧ modRepCount (m₁ * m₂) A z ≤ K₁ * K₂) ∧
  (∀ K : ℕ, 3 ≤ K → ∀ r : ℝ, 0 < r → r < 1 →
    (0 : ℝ) < ((K : ℝ) - 2 * r) / (1 - r ^ 2))

/-- Proof of `ErdosTuranThreeMethodBarriers`. -/
theorem erdosTuranThreeMethodBarriers_proved : ErdosTuranThreeMethodBarriers :=
  ⟨exists_finite_sidon_covering_int,
   fun _ _ _ _ hcop _ _ A₁ A₂ h1 h2 => modBasis_prod_lifting hcop A₁ A₂ h1 h2,
   fun _ hK _ hr0 hr1 => gf_sign_barrier_positivity hK hr0 hr1⟩

/-! ## Open next questions in the vein -/

/-- **Erdős–Turán Conjecture on Additive Bases (1941, Erdős Problem #28)**:
For every asymptotic additive basis `A ⊆ ℕ` of order 2, the ordered representation function
`repCount A n` is unbounded (`∀ K, ∃ n, K < repCount A n`, equivalently `limsup repCount A n = ∞`). -/
@[open_question, search_keys "Erdos-Turan conjecture" "additive basis" "representation function" "Erdos Problem 28"]
def ErdosTuranAdditiveBasisOpenConjecture : Prop :=
  ErdosTuranAdditiveBasisConjecture

/-- **Unconditional Asymptotic Threshold `limsup repCount A n ≥ 4`**:
Does every asymptotic additive basis `A ⊆ ℕ` of order 2 satisfy `∀ M, ∃ n ≥ M, 4 ≤ repCount A n`?
Proved by Li–Zhang (2026) under the assumption that the exceptional set has density `< 1`, but
still open unconditionally in full generality. -/
@[open_question, search_keys "Erdos-Turan limsup >= 4" "Li Zhang 2026 additive basis" "limsup repCount >= 4"]
def ErdosTuranLimsupAtLeastFour : Prop :=
  ∀ A : Set ℕ, IsAsymptoticBasis2 A → ∀ M : ℕ, ∃ n ≥ M, 4 ≤ repCount A n

end TruthMines.ErdosTuranAdditiveBases
