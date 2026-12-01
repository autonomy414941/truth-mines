import TruthMines.Frontier
import TruthMines.PostnikovStanley.Pattern4231

/-!
# Named Questions and Frontier for Postnikov–Stanley Polynomial SCNP

This module registers the settled all-`n` theorems arising from:
- Serena An, Katherine Tung, and Yuchong Zhang, *Newton polytopes of dual Schubert polynomials*,
  *Algebraic Combinatorics* 8(6), pp. 1459–1472 (`doi:10.5802/alco.450`, `arXiv:2411.16654`),
  the two halves of Conjecture 6.2 (labelled (a) and (b) in Shah's Conjecture 1.1; numbered
  Conjecture 5.2 in `arXiv:2411.16654v1`), and
- Kian C. Shah, *A counterexample to the conjecture on single-chain Newton polytopes of
  Postnikov–Stanley polynomials*, `arXiv:2611.37903v1` (27 Nov 2026), Conjecture 1.1 and
  Open Problem 1.

## SCNP formulations
An–Tung–Zhang (Def. 3.1) and Shah (Def. 1.3) state SCNP via monomial-support equality
`(chainWeight C).support = (postnikovStanleyPoly u w).support` (`HasSupportSCNP`).
We also formalize real convex-hull equality `newtonPolytope (chainWeight C) = newtonPolytope D_u^w`
(`HasSCNP`). By saturated-Newton-polytope results (An–Tung–Zhang, Prop. 3.3), the two definitions
are equivalent; our Lean proofs need only the elementary implication `HasSupportSCNP u w → HasSCNP u w`
(`hasSCNP_of_hasSupportSCNP`), so `¬ HasSCNP u w` directly implies `¬ HasSupportSCNP u w`
(`exists_not_hasSupportSCNP_of_contains_4231`, `exists_not_hasSupportSCNP_of_contains_1324`).
For frozen-entry insertion inheritance (`FrozenEntrySCNPInheritance`), we prove the implication
directly under both `HasSCNP` and `HasSupportSCNP`.

## Settled
1. `PostnikovStanley4231NonSCNP` — Complete all-`n` proof of the "if" direction of the `4231` half
   of An–Tung–Zhang Conjecture 6.2 (Shah Conjecture 1.1(b); Conjecture 5.2 in `arXiv:2411.16654v1`;
   confirmed computationally only for `n ≤ 10` in Shah): every permutation `w ∈ S_n` containing
   `4231` has some `u ≤ w` in strong Bruhat order with `¬ HasSCNP u w` (and hence
   `¬ HasSupportSCNP u w`). This also settles the `π = 4231` case of Shah Open Problem 1.
2. `PostnikovStanley1324NonSCNP` — Complete all-`n` proof of the "if" direction of the `1324` half
   of An–Tung–Zhang Conjecture 6.2 (Shah Conjecture 1.1(a); Conjecture 5.2 in `arXiv:2411.16654v1`),
   via left-reversal symmetry `w₀ * ·`.
3. `FrozenEntrySCNPInheritance` — Partial result toward Shah Open Problem 1 (frozen-entry regime):
   every single-entry insertion `insertPerm q v` preserving `leftGreaterCount` at `q` (including
   all four boundary insertions `q = 0`, `q = last`, `v = 0`, `v = last`) preserves strong Bruhat
   order and inherits failure of both `HasSCNP` and `HasSupportSCNP` for arbitrary intervals `[σ, π]`.

## Open directions left outside this formalization
- Shah Open Problem 1 (general non-frozen interior insertions): inheritance of SCNP failure for
  arbitrary bad patterns `π` beyond `4231`/`1324` when the inserted entry is not frozen.
- Shah Open Problem 2: determining whether the eight minimal bad patterns found for `n ≤ 10`
  (of sizes 4, 6, 7, 7, 10, 10, 10, 10, starting with `4231` and Shah's `n = 6` counterexample
  `541632`) form the complete pattern-avoidance basis for SCNP.
-/

set_option autoImplicit false

namespace TruthMines.PostnikovStanley

/-! ## Settled questions -/

/-- **4231 half of An–Tung–Zhang Conjecture 6.2, "if" direction** (labelled (b) in Shah
`arXiv:2611.37903v1`, Conjecture 1.1; Conjecture 5.2 in `arXiv:2411.16654v1`):
For every `n : ℕ` and every permutation `w ∈ S_n` containing the pattern `4231`, there exists
`u ≤ w` in strong Bruhat order such that `D_u^w` fails `HasSCNP` (and hence `HasSupportSCNP`). -/
@[open_question, search_keys "2411.16654" "2611.37903" "Postnikov-Stanley" "4231" "SCNP"]
def PostnikovStanley4231NonSCNP : Prop :=
  ∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
    ContainsPattern w pattern4231 →
    ∃ u : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSCNP u w

theorem postnikovStanley4231NonSCNP_proved : PostnikovStanley4231NonSCNP :=
  fun _ _ h => exists_not_hasSCNP_of_contains_4231 h

/-- **1324 half of An–Tung–Zhang Conjecture 6.2, "if" direction** (labelled (a) in Shah
`arXiv:2611.37903v1`, Conjecture 1.1; Conjecture 5.2 in `arXiv:2411.16654v1`):
For every `n : ℕ` and every permutation `u ∈ S_n` containing the pattern `1324`, there exists
`w ≥ u` in strong Bruhat order such that `D_u^w` fails `HasSCNP` (and hence `HasSupportSCNP`). -/
@[open_question, search_keys "2411.16654" "2611.37903" "Postnikov-Stanley" "1324" "SCNP"]
def PostnikovStanley1324NonSCNP : Prop :=
  ∀ (n : ℕ) (u : Equiv.Perm (Fin n)),
    ContainsPattern u pattern1324 →
    ∃ w : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSCNP u w

theorem postnikovStanley1324NonSCNP_proved : PostnikovStanley1324NonSCNP :=
  fun _ _ h => exists_not_hasSCNP_of_contains_1324 h

/-- **Partial Result toward Shah Open Problem 1 (`arXiv:2611.37903v1`, Frozen-Entry Regime)**:
Whenever `σ ≤ π` in `S_k` and inserting value `v` at position `q` preserves `leftGreaterCount` at
`q` (which holds automatically for all four boundary insertions `q = 0`, `q = last`, `v = 0`,
`v = last`), the lifted pair `[insertPerm q v σ, insertPerm q v π]` in `S_{k+1}` satisfies strong
Bruhat order and inherits failure of both `HasSCNP` (real Newton polytope equality) and
`HasSupportSCNP` (monomial-support equality, ATZ Def. 3.1 / Shah Def. 1.3).
(Non-frozen interior insertions for general bad patterns outside `4231`/`1324` remain open.) -/
@[open_question, search_keys "2611.37903" "Postnikov-Stanley" "Open Problem 1" "SCNP" "inheritance"]
def FrozenEntrySCNPInheritance : Prop :=
  ∀ (k : ℕ) (q v : Fin (k + 1)) (σ π : Equiv.Perm (Fin k)),
    BruhatLe σ π →
    leftGreaterCount (insertPerm q v σ) q = leftGreaterCount (insertPerm q v π) q →
    BruhatLe (insertPerm q v σ) (insertPerm q v π) ∧
      (¬ HasSCNP σ π → ¬ HasSCNP (insertPerm q v σ) (insertPerm q v π)) ∧
      (¬ HasSupportSCNP σ π → ¬ HasSupportSCNP (insertPerm q v σ) (insertPerm q v π))

theorem frozenEntrySCNPInheritance_proved : FrozenEntrySCNPInheritance := by
  intro _ q v _ _ hle hlg
  let D := insertPermFrozenData q v hlg
  exact ⟨⟨D.chainFromReduced hle.some⟩, D.not_hasSCNP, D.not_hasSupportSCNP⟩

end TruthMines.PostnikovStanley
