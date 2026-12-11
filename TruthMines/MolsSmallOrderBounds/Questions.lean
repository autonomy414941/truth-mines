import TruthMines.Frontier
import TruthMines.MolsSmallOrderBounds.WilsonOneSpikeTruncation

/-!
# Named Questions and Frontier for Small-Order Mutually Orthogonal Latin Squares (`n < 500`)

This module registers ten newly settled lower bounds on `maxMOLS n` (`N(n)`, OEIS `A001438` /
Erdős Problem `#724`) for orders `n < 500`, strictly improving both the December 2024 benchmark
table of A. Miller, R. J. R. Abel, I. Valkov, and D. Fraser (*Symmetry* 16(12), 1678, Table 1)
and the November 2026 improvements of C. D. Rosin (`arXiv:2611.16299v1`), together with the sharp
Row-Quotient Width Barrier for pure and single-infinity `(G, K)`-relative difference matrices and
three open small-order frontier questions.
-/

set_option autoImplicit false

namespace TruthMines.MolsSmallOrderBounds

/-! ## Settled World-Record Lower Bounds (`n < 500`, OEIS `A001438`) -/

/-- **New lower bound `7 ≤ maxMOLS 134`** (`134 = 7 * 19 + 1`, improving `6` in Miller et al. 2024
and Rosin 2026) via a `14 × 9` quadratic-character RDM over `ZMod 7 × ZMod 19` with `GF(8)` hole
filling. -/
@[open_question, search_keys "A001438" "maxMOLS 134" "mutually orthogonal Latin squares 134"]
def MolsOrder134AtLeastSeven : Prop :=
  7 ≤ maxMOLS 134

theorem molsOrder134AtLeastSeven_proved : MolsOrder134AtLeastSeven :=
  seven_le_maxMOLS_134

/-- **New lower bound `7 ≤ maxMOLS 190`** (`190 = 7 * 27 + 1`, improving `6` in Miller et al. 2024
and Rosin 2026) via a `14 × 9` quadratic-character RDM over `ZMod 7 × GF(27)` with `GF(8)` hole
filling. -/
@[open_question, search_keys "A001438" "maxMOLS 190" "mutually orthogonal Latin squares 190"]
def MolsOrder190AtLeastSeven : Prop :=
  7 ≤ maxMOLS 190

theorem molsOrder190AtLeastSeven_proved : MolsOrder190AtLeastSeven :=
  seven_le_maxMOLS_190

/-- **New lower bound `7 ≤ maxMOLS 204`** (`204 = 7 * 29 + 1`, improving `6` in Miller et al. 2024
and Rosin 2026) via a `14 × 9` quadratic-character RDM over `ZMod 7 × ZMod 29` with `GF(8)` hole
filling. -/
@[open_question, search_keys "A001438" "maxMOLS 204" "mutually orthogonal Latin squares 204"]
def MolsOrder204AtLeastSeven : Prop :=
  7 ≤ maxMOLS 204

theorem molsOrder204AtLeastSeven_proved : MolsOrder204AtLeastSeven :=
  seven_le_maxMOLS_204

/-- **New lower bound `7 ≤ maxMOLS 218`** (`218 = 7 * 31 + 1`, improving `6` in Miller et al. 2024
and Rosin 2026) via a `14 × 9` quadratic-character RDM over `ZMod 7 × ZMod 31` with `GF(8)` hole
filling. -/
@[open_question, search_keys "A001438" "maxMOLS 218" "mutually orthogonal Latin squares 218"]
def MolsOrder218AtLeastSeven : Prop :=
  7 ≤ maxMOLS 218

theorem molsOrder218AtLeastSeven_proved : MolsOrder218AtLeastSeven :=
  seven_le_maxMOLS_218

/-- **New lower bound `8 ≤ maxMOLS 249`** (`249 = 8 * 31 + 1`, improving `7` in Miller et al. 2024
and Rosin 2026) via a `16 × 10` Bose–Bush quadratic-character RDM over `GF(2)^3 × ZMod 31` with
`GF(9)` hole filling. -/
@[open_question, search_keys "A001438" "maxMOLS 249" "mutually orthogonal Latin squares 249"]
def MolsOrder249AtLeastEight : Prop :=
  8 ≤ maxMOLS 249

theorem molsOrder249AtLeastEight_proved : MolsOrder249AtLeastEight :=
  eight_le_maxMOLS_249

/-- **New lower bound `7 ≤ maxMOLS 260`** (`260 = 7 * 37 + 1`, improving `6` in Miller et al. 2024
and Rosin 2026) via a `14 × 9` quadratic-character RDM over `ZMod 7 × ZMod 37` with `GF(8)` hole
filling. -/
@[open_question, search_keys "A001438" "maxMOLS 260" "mutually orthogonal Latin squares 260"]
def MolsOrder260AtLeastSeven : Prop :=
  7 ≤ maxMOLS 260

theorem molsOrder260AtLeastSeven_proved : MolsOrder260AtLeastSeven :=
  seven_le_maxMOLS_260

/-- **New lower bound `7 ≤ maxMOLS 330`** (`330 = 7 * 47 + 1`, improving `6` in Miller et al. 2024
and Rosin 2026) via a `14 × 9` quadratic-character RDM over `ZMod 7 × ZMod 47` with `GF(8)` hole
filling. -/
@[open_question, search_keys "A001438" "maxMOLS 330" "mutually orthogonal Latin squares 330"]
def MolsOrder330AtLeastSeven : Prop :=
  7 ≤ maxMOLS 330

theorem molsOrder330AtLeastSeven_proved : MolsOrder330AtLeastSeven :=
  seven_le_maxMOLS_330

/-- **New lower bound `8 ≤ maxMOLS 345`** (`345 = 8 * 43 + 1`, improving `7` in Miller et al. 2024
and Rosin 2026) via a `16 × 10` Bose–Bush quadratic-character RDM over `GF(2)^3 × ZMod 43` with
`GF(9)` hole filling. -/
@[open_question, search_keys "A001438" "maxMOLS 345" "mutually orthogonal Latin squares 345"]
def MolsOrder345AtLeastEight : Prop :=
  8 ≤ maxMOLS 345

theorem molsOrder345AtLeastEight_proved : MolsOrder345AtLeastEight :=
  eight_le_maxMOLS_345

/-- **New lower bound `7 ≤ maxMOLS 478`** (`478 = 53 * 9 + 1`, improving `6` in Miller et al. 2024
and Rosin 2026) via Wilson's one-spike truncated transversal design combining `OA(81, 9, 10)`,
`OA(2809, 53, 9)`, and `OA(2916, 54, 9)` (derived unconditionally from `9 ≤ maxMOLS 54`). -/
@[open_question, search_keys "A001438" "maxMOLS 478" "mutually orthogonal Latin squares 478"]
def MolsOrder478AtLeastSeven : Prop :=
  7 ≤ maxMOLS 478

theorem molsOrder478AtLeastSeven_proved : MolsOrder478AtLeastSeven :=
  seven_le_maxMOLS_478

/-- **New lower bound `7 ≤ maxMOLS 498`** (`498 = 7 * 71 + 1`, improving `6` in Miller et al. 2024
and Rosin 2026) via a `14 × 9` quadratic-character RDM over `ZMod 7 × ZMod 71` with `GF(8)` hole
filling. -/
@[open_question, search_keys "A001438" "maxMOLS 498" "mutually orthogonal Latin squares 498"]
def MolsOrder498AtLeastSeven : Prop :=
  7 ≤ maxMOLS 498

theorem molsOrder498AtLeastSeven_proved : MolsOrder498AtLeastSeven :=
  seven_le_maxMOLS_498

/-! ## Settled Structural Obstruction Theorem -/

/-- **Row-Quotient Width Barrier for Pure and Single-Infinity `(G, K)`-Relative Difference
Matrices**:
For every nonempty row index type `ρ`, every additive abelian group `G`, and every additive
subgroup `K` with finite quotient `G ⧸ K`:
- every pure `(G, K)`-RDM of width `k + 2` satisfies `k ≤ |G ⧸ K| - 2`, and
- every single-infinity `(G, K)`-RDM of width `k + 2` satisfies `k ≤ |G ⧸ K| - 1`. -/
@[open_question, search_keys "relative difference matrix" "quotient width barrier" "2611.16299"]
def RdmRowQuotientWidthBarrier : Prop :=
  ∀ (ρ G : Type) [Fintype ρ] [Nonempty ρ] [AddCommGroup G]
    (K : AddSubgroup G) [Fintype (G ⧸ K)] (k : ℕ),
    (Nonempty (RelativeDifferenceMatrix ρ G K (k + 2)) → k ≤ Fintype.card (G ⧸ K) - 2) ∧
    (Nonempty (SingleInfinityRDM ρ G K (k + 2)) → k ≤ Fintype.card (G ⧸ K) - 1)

theorem rdmRowQuotientWidthBarrier_proved : RdmRowQuotientWidthBarrier := by
  intro ρ G _ _ _ K _ k
  exact ⟨fun ⟨D⟩ => D.mols_le_quotient_sub_two K,
         fun ⟨D⟩ => D.mols_le_quotient_sub_one K⟩

/-! ## Open Frontier Questions in Small-Order MOLS -/

/-- **Existence of a Triple of Mutually Orthogonal Latin Squares of Order `10`**
(OEIS `A001438`, Erdős Problem `#724`):
Do there exist three pairwise orthogonal Latin squares of order `10` (`3 ≤ maxMOLS 10`)?
Currently `2 ≤ maxMOLS 10` (Bose, Shrikhande, and Parker 1959) and `maxMOLS 10 ≤ 8`
(Lam, Thiel, and Swiercz 1989). -/
@[open_question, search_keys "A001438" "maxMOLS 10" "triple of mutually orthogonal Latin squares of order 10"]
def TripleOfMolsOrderTenQuestion : Prop :=
  3 ≤ maxMOLS 10

/-- **Five Mutually Orthogonal Latin Squares of Order `14`**
(OEIS `A001438`, Todorov 1985):
Do there exist five pairwise orthogonal Latin squares of order `14` (`5 ≤ maxMOLS 14`)? -/
@[open_question, search_keys "A001438" "maxMOLS 14" "five mutually orthogonal Latin squares of order 14"]
def FiveMolsOrderFourteenQuestion : Prop :=
  5 ≤ maxMOLS 14

/-- **Eight Mutually Orthogonal Latin Squares of Order `57`**
(OEIS `A001438`, `57 = 8 * 7 + 1`):
Do there exist eight pairwise orthogonal Latin squares of order `57` (`8 ≤ maxMOLS 57`)?
At `(h, q) = (8, 7)`, `RdmRowQuotientWidthBarrier` blocks all `(G, K)` pure RDMs at `k ≤ 5` and
all single-infinity `(G, K)`-RDMs at `k ≤ 6`, so improving `7 ≤ maxMOLS 57` requires a
non-`K`-hole construction. -/
@[open_question, search_keys "A001438" "maxMOLS 57" "eight mutually orthogonal Latin squares of order 57"]
def EightMolsOrderFiftySevenQuestion : Prop :=
  8 ≤ maxMOLS 57

end TruthMines.MolsSmallOrderBounds
