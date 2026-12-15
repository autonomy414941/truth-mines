import TruthMines.AndrewsCurtisConjecture.LengthFourteenAndBenchmarkCollapses

/-!
# Full `Aut(F₂)`-Invariance of `X1` and Collapse of 9 Length-14 Census Block Representatives

This module establishes literal `ACEquiv` merges across the explicit length-14 block representatives
from Gaur's length-14 census (`10.5281/zenodo.24035724`, November 2026):

- `acEquiv_autF2_length14CensusX1`, `acEquiv_twistedBSTower_two_one_length14CensusX1`,
  `acEquiv_autF2_twistedBSTower_two_one`:
  Proves that `length14CensusX1 = ⟨x, y | x⁴ y³, x y x y² x y⁻¹⟩` (and
  `twistedBSTower 2 1 3 1 = ⟨x, y | x⁵ y x⁻² y, y² x y⁻¹ x⟩`) is `ACEquiv`-invariant under the
  full automorphism group `MulAut (FreeGroup (Fin 2))`.
- `collapse_X1_block2_autF2`, `collapse_X1_block3_autF2`, `collapse_X1_block4_autF2`,
  `collapse_X3_nonMS_block_autF2`, `collapse_X4_nonMS_block_autF2`:
  Proves `∀ φ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut φ rep) target` for the five secondary
  length-14 block representatives `rep`, collapsing the 9 explicit length-14 block representatives
  (`X1`, `X1_block2`, `X1_block3`, `X1_block4`, `X2`, `14_1`, `X3_block2`, `14_2`, `X4_block2`) to
  at most 4 literal `ACEquiv` classes (`X1`, `X2`, `14_1 = P₂(2)`, `14_2 = SBM(2, 2)`).
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-- Second-slot twisted Baumslag–Solitar relator `R_tw,Y(b, d) = y^(b + d) * x * (y^b)⁻¹ * x`. -/
def twistedBSRelatorY (b d : ℤ) : FreeGroup (Fin 2) :=
  genY ^ (b + d) * genX * (genY ^ b)⁻¹ * genX

/-- Twisted Baumslag–Solitar presentation
`T(a, b; c, d) = ⟨x, y | x^(a+c) y x⁻ᵃ y, y^(b+d) x y⁻ᵇ x⟩` (used at `(2, 1, 3, 1)` for `X1`). -/
def twistedBSTower (a b c d : ℤ) : BalancedPresentation 2 :=
  ![twistedBSRelator a c, twistedBSRelatorY b d]

/-! ### Full `Aut(F₂)`-Invariance of `X1` and Length-14 Block Representative Collapses -/

/-- Gaur's 22-presentation length-14 orbit leader `X1 = ⟨x, y | x⁴ y³, x y x y² x y⁻¹⟩`. -/
def length14CensusX1 : BalancedPresentation 2 :=
  ![genX ^ 4 * genY ^ 3, genX * genY * genX * genY ^ 2 * genX * genY⁻¹]

/-- Second literal-AC block of `X1` (`AABAbab, ABaBAbb`). -/
def length14CensusX1Block2 : BalancedPresentation 2 :=
  ![genX ^ 2 * genY * genX * genY⁻¹ * genX⁻¹ * genY⁻¹,
    genX * genY * genX⁻¹ * genY * genX * genY⁻¹ ^ 2]

/-- Third literal-AC block of `X1` (`AABabaB, ABaBAbb`). -/
def length14CensusX1Block3 : BalancedPresentation 2 :=
  ![genX ^ 2 * genY * genX⁻¹ * genY⁻¹ * genX⁻¹ * genY,
    genX * genY * genX⁻¹ * genY * genX * genY⁻¹ ^ 2]

/-- Fourth literal-AC block of `X1` (`AABaB, ABBBBBAbb`). -/
def length14CensusX1Block4 : BalancedPresentation 2 :=
  ![genX ^ 2 * genY * genX⁻¹ * genY, genX * genY ^ 5 * genX * genY⁻¹ ^ 2]

/-- Non-Miller–Schupp literal-AC block of `X3` (`AABBaab, ABABabb`). -/
def length14CensusX3Block2 : BalancedPresentation 2 :=
  ![genX ^ 2 * genY ^ 2 * genX⁻¹ ^ 2 * genY⁻¹,
    genX * genY * genX * genY * genX⁻¹ * genY⁻¹ ^ 2]

/-- Non-Miller–Schupp literal-AC block of `X4` (`AABAAbb, ABBAbab`). -/
def length14CensusX4Block2 : BalancedPresentation 2 :=
  ![genX ^ 2 * genY * genX ^ 2 * genY⁻¹ ^ 2,
    genX * genY ^ 2 * genX * genY⁻¹ * genX⁻¹ * genY⁻¹]

lemma acEquiv_quotient_step {P Q R : BalancedPresentation 2}
    (φ : MulAut (FreeGroup (Fin 2)))
    (hAut : ∀ ψ : MulAut (FreeGroup (Fin 2)), ACEquiv (applyAut ψ R) R)
    (hStep : ACEquiv P (applyAut φ Q))
    (hRest : ACEquiv Q R) : ACEquiv P R :=
  hStep.trans ((acEquiv_applyAut φ hRest).trans (hAut φ))

private def segs_x1_tx : List (List AtomicMove × WordPair) := [
  ([.invSecond, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi],
   ([letY, letXi, letYi, letXi, letY, letX, letX, letX], [letYi, letXi, letY, letXi, letYi, letYi, letXi, letY, letX])),
  ([.conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .invSecond, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjSecondGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .invFirst, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjFirstGen letYi],
   ([letX, letY, letXi, letYi, letYi, letXi, letY], [letYi, letX, letY, letX, letY, letXi, letY, letX, letYi])),
  ([.mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjSecondGen letY],
   ([letY, letX, letYi, letXi, letXi, letYi, letX, letX], [letXi, letY, letXi, letYi, letX, letX, letYi])),
  ([.conjSecondGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .invSecond, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .invSecond, .conjSecondGen letX, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX],
   ([letYi, letXi, letYi, letX, letY, letX], [letXi, letYi, letXi, letYi, letX, letX, letX, letX, letX, letYi, letXi])),
  ([.mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .invFirst, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .invFirst, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letY],
   ([letX, letY, letXi, letXi, letY, letY, letX, letYi, letYi], [letY, letXi, letYi, letYi, letX, letX, letX, letYi, letXi])),
  ([.mulSecondByFirst, .conjSecondGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .invSecond, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .invFirst, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi],
   ([letY, letXi, letYi, letX, letX, letYi, letXi, letXi], [letX, letYi, letXi, letXi, letYi, letX, letY])),
  ([.conjFirstGen letYi, .invSecond, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .invSecond, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi],
   ([letXi, letYi, letX, letX, letYi, letYi, letXi, letXi], [letX, letY, letXi, letYi, letXi, letY, letX])),
  ([.mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .invSecond, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .invSecond, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letY, .mulFirstBySecond],
   ([letY, letXi, letYi, letYi, letX, letY, letY, letX, letYi, letXi, letYi], [letX, letY, letY, letY, letX, letYi, letXi, letYi])),
  ([.conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .invSecond, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .invSecond, .conjSecondGen letX],
   ([letYi, letXi, letXi, letYi, letXi, letYi, letX], [letY, letX, letY, letX, letY, letX, letY, letXi, letYi, letYi, letXi])),
  ([.conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .invSecond, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letX, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .invSecond, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .invFirst],
   ([letX, letY, letY, letY, letX, letY, letY, letX], [letYi, letYi, letXi, letY, letX, letY, letX, letY, letX, letY, letXi])),
  ([.conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .conjFirstGen letXi, .conjFirstGen letXi, .invSecond, .conjSecondGen letY, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .mulFirstBySecond, .invSecond, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letXi, .invSecond, .mulFirstBySecond, .invSecond, .mulFirstBySecond, .invSecond, .invFirst, .invSecond, .mulSecondByFirst],
   ([letY, letX, letY, letX, letY, letX, letYi, letXi, letXi], [letYi, letYi, letYi, letXi, letYi, letYi, letXi, letXi])),
  ([.invSecond, .mulFirstBySecond, .conjFirstGen letYi, .conjSecondGen letXi],
   ([letX, letY, letX, letY, letX, letY, letX, letY, letY, letY, letY], [letX, letY, letY, letX, letY, letY, letY, letX]))
]

private lemma acEquiv_segs_x1_tx :
    ACEquiv (evalPair ([letX, letX, letX, letX, letY, letY, letY], [letX, letY, letX, letY, letY, letX, letYi])) (evalPair ([letX, letY, letX, letY, letX, letY, letX, letY, letY, letY, letY], [letX, letY, letY, letX, letY, letY, letY, letX])) :=
  acEquiv_of_checkAtomicSegments (maxRel := 24) (maxTot := 35) (segs := segs_x1_tx) rfl

private def segs_x1_sw : List (List AtomicMove × WordPair) := [
  ([.invSecond, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi],
   ([letY, letXi, letYi, letXi, letY, letX, letX, letX], [letYi, letXi, letY, letXi, letYi, letYi, letXi, letY, letX])),
  ([.conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .invSecond, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjSecondGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .invFirst, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjFirstGen letYi],
   ([letX, letY, letXi, letYi, letYi, letXi, letY], [letYi, letX, letY, letX, letY, letXi, letY, letX, letYi])),
  ([.mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY],
   ([letX, letY, letY, letX, letYi, letXi, letYi], [letXi, letY, letX, letYi, letX, letY, letXi])),
  ([.conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .mulFirstBySecond, .conjFirstGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY],
   ([letXi, letXi, letXi, letYi, letYi, letX, letY, letX, letYi], [letXi, letYi, letYi, letX, letYi, letXi, letY, letY])),
  ([.conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .invSecond, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .invFirst, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .invFirst],
   ([letY, letX, letYi, letX, letY, letXi], [letY, letXi, letYi, letXi, letXi, letY, letX, letX, letX])),
  ([.conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .invSecond, .conjSecondGen letX, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letXi, .invFirst, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond],
   ([letYi, letX, letX, letYi, letXi, letY, letY, letXi, letYi, letXi, letY], [letX, letX, letY, letXi, letYi, letXi, letY])),
  ([.conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .invSecond, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letYi, .invSecond, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX],
   ([letY, letX, letYi, letXi, letY, letXi, letYi, letX, letX, letYi, letXi, letXi, letYi], [letX, letYi, letXi, letXi, letYi, letX, letY])),
  ([.conjFirstGen letYi, .conjFirstGen letXi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .invSecond, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .invSecond, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst],
   ([letY, letXi, letYi, letYi, letX, letYi, letXi], [letX, letY, letXi, letYi, letXi, letY, letX, letY, letXi, letYi, letYi, letX, letYi, letXi])),
  ([.conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .invSecond, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .invSecond, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .mulFirstBySecond],
   ([letYi, letXi, letY, letXi, letYi, letXi, letYi, letX, letYi, letXi, letYi, letX, letY], [letY, letY, letX, letYi, letXi, letYi, letX, letY])),
  ([.conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .invFirst, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .invSecond, .mulFirstBySecond, .invSecond, .invFirst, .invSecond, .mulSecondByFirst, .invSecond, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX],
   ([letY, letY, letY, letY, letX, letX, letX], [letY, letX, letY, letX, letX, letY, letXi]))
]

private lemma acEquiv_segs_x1_sw :
    ACEquiv (evalPair ([letX, letX, letX, letX, letY, letY, letY], [letX, letY, letX, letY, letY, letX, letYi])) (evalPair ([letY, letY, letY, letY, letX, letX, letX], [letY, letX, letY, letX, letX, letY, letXi])) :=
  acEquiv_of_checkAtomicSegments (maxRel := 17) (maxTot := 25) (segs := segs_x1_sw) rfl

private def segs_x1_b2 : List (List AtomicMove × WordPair) := [
  ([.invSecond, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi],
   ([letY, letXi, letYi, letXi, letY, letX, letX, letX], [letYi, letXi, letY, letXi, letYi, letYi, letXi, letY, letX])),
  ([.conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .invSecond, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjSecondGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .invFirst, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjFirstGen letYi],
   ([letX, letY, letXi, letYi, letYi, letXi, letY], [letYi, letX, letY, letX, letY, letXi, letY, letX, letYi])),
  ([.mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY],
   ([letX, letY, letY, letX, letYi, letXi, letYi], [letXi, letY, letX, letYi, letX, letY, letXi])),
  ([.conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .mulFirstBySecond, .conjFirstGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY],
   ([letXi, letXi, letXi, letYi, letYi, letX, letY, letX, letYi], [letXi, letYi, letYi, letX, letYi, letXi, letY, letY])),
  ([.conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .invSecond, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .invFirst, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .invFirst],
   ([letY, letX, letYi, letX, letY, letXi], [letY, letXi, letYi, letXi, letXi, letY, letX, letX, letX])),
  ([.conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .invSecond, .conjSecondGen letX, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letXi, .invFirst, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond],
   ([letYi, letX, letX, letYi, letXi, letY, letY, letXi, letYi, letXi, letY], [letX, letX, letY, letXi, letYi, letXi, letY])),
  ([.conjFirstGen letY, .conjFirstGen letXi, .invFirst, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letXi, .invFirst, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjFirstGen letX, .mulSecondByFirst],
   ([letY, letY, letXi, letYi, letX, letYi, letXi], [letX, letY, letXi, letY, letXi, letYi, letYi, letXi, letY, letY, letY, letXi, letYi, letX, letYi, letXi])),
  ([.conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .invFirst, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .invFirst, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .invSecond, .mulFirstBySecond, .invSecond, .invFirst, .invSecond, .mulSecondByFirst, .invSecond, .mulFirstBySecond, .invFirst, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY],
   ([letXi, letYi, letX, letX, letY, letX, letYi], [letY, letY, letXi, letYi, letX, letYi, letXi])),
  ([.conjFirstGen letX, .conjFirstGen letY, .invSecond],
   ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letY, letXi, letY, letX, letYi, letYi]))
]

private lemma acEquiv_segs_x1_b2 :
    ACEquiv (evalPair ([letX, letX, letX, letX, letY, letY, letY], [letX, letY, letX, letY, letY, letX, letYi])) (evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letY, letXi, letY, letX, letYi, letYi])) :=
  acEquiv_of_checkAtomicSegments (maxRel := 17) (maxTot := 25) (segs := segs_x1_b2) rfl

private def segs_x1_b3 : List (List AtomicMove × WordPair) := [
  ([.invSecond, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi],
   ([letY, letXi, letYi, letXi, letY, letX, letX, letX], [letYi, letXi, letY, letXi, letYi, letYi, letXi, letY, letX])),
  ([.conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .invSecond, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjSecondGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .invFirst, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjFirstGen letYi],
   ([letX, letY, letXi, letYi, letYi, letXi, letY], [letYi, letX, letY, letX, letY, letXi, letY, letX, letYi])),
  ([.mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY],
   ([letX, letY, letY, letX, letYi, letXi, letYi], [letXi, letY, letX, letYi, letX, letY, letXi])),
  ([.conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .mulFirstBySecond, .conjFirstGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY],
   ([letXi, letXi, letXi, letYi, letYi, letX, letY, letX, letYi], [letXi, letYi, letYi, letX, letYi, letXi, letY, letY])),
  ([.conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .invSecond, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .invFirst, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .invFirst],
   ([letY, letX, letYi, letX, letY, letXi], [letY, letXi, letYi, letXi, letXi, letY, letX, letX, letX])),
  ([.conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .invSecond, .conjSecondGen letX, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letXi, .invFirst, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond],
   ([letYi, letX, letX, letYi, letXi, letY, letY, letXi, letYi, letXi, letY], [letX, letX, letY, letXi, letYi, letXi, letY])),
  ([.conjFirstGen letY, .conjFirstGen letXi, .invSecond, .mulFirstBySecond, .invSecond, .invFirst, .invSecond, .mulSecondByFirst, .invSecond, .mulFirstBySecond, .invSecond, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letY],
   ([letX, letX, letY, letXi, letYi, letXi, letY], [letX, letY, letXi, letY, letX, letYi, letYi]))
]

private lemma acEquiv_segs_x1_b3 :
    ACEquiv (evalPair ([letX, letX, letX, letX, letY, letY, letY], [letX, letY, letX, letY, letY, letX, letYi])) (evalPair ([letX, letX, letY, letXi, letYi, letXi, letY], [letX, letY, letXi, letY, letX, letYi, letYi])) :=
  acEquiv_of_checkAtomicSegments (maxRel := 17) (maxTot := 25) (segs := segs_x1_b3) rfl

private def segs_x1_b4 : List (List AtomicMove × WordPair) := [
  ([.invSecond, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi],
   ([letY, letXi, letYi, letXi, letY, letX, letX, letX], [letYi, letXi, letY, letXi, letYi, letYi, letXi, letY, letX])),
  ([.conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .invSecond, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjSecondGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .invFirst, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjFirstGen letYi],
   ([letX, letY, letXi, letYi, letYi, letXi, letY], [letYi, letX, letY, letX, letY, letXi, letY, letX, letYi])),
  ([.mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letX, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY],
   ([letX, letY, letY, letX, letYi, letXi, letYi], [letXi, letY, letX, letYi, letX, letY, letXi])),
  ([.conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .mulFirstBySecond, .conjFirstGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY],
   ([letXi, letXi, letXi, letYi, letYi, letX, letY, letX, letYi], [letXi, letYi, letYi, letX, letYi, letXi, letY, letY])),
  ([.conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .invFirst, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .invSecond, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .invSecond, .conjSecondGen letY, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .invSecond, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi],
   ([letX, letY, letX, letX, letY, letXi, letXi, letY, letX], [letY, letXi, letY, letX, letYi, letX])),
  ([.conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .invSecond, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .invSecond, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .invSecond, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .invSecond, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .invSecond, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi],
   ([letX, letX, letY, letXi, letY, letXi, letYi, letXi, letY, letX, letX], [letXi, letY, letXi, letYi, letX, letYi])),
  ([.conjFirstGen letXi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letYi, .invFirst, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .invSecond, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .invFirst, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letXi],
   ([letYi, letXi, letY, letY, letXi, letYi, letX], [letY, letX, letX, letY, letXi, letYi, letXi])),
  ([.invSecond, .conjSecondGen letXi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letYi, .invSecond, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .mulFirstBySecond, .conjFirstGen letY],
   ([letXi, letY, letXi, letYi, letX, letX, letYi, letYi, letXi, letXi, letYi, letX], [letX, letYi, letXi, letXi, letYi, letX, letY])),
  ([.conjFirstGen letX, .conjFirstGen letYi, .invSecond, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .mulSecondByFirst, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjFirstGen letY, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letX, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letY, .invFirst],
   ([letXi, letY, letX, letX, letY], [letYi, letX, letY, letY, letY, letY, letY, letX, letYi])),
  ([.conjFirstGen letX, .conjFirstGen letYi, .conjSecondGen letY],
   ([letX, letX, letY, letXi, letY], [letX, letY, letY, letY, letY, letY, letX, letYi, letYi]))
]

private lemma acEquiv_segs_x1_b4 :
    ACEquiv (evalPair ([letX, letX, letX, letX, letY, letY, letY], [letX, letY, letX, letY, letY, letX, letYi])) (evalPair ([letX, letX, letY, letXi, letY], [letX, letY, letY, letY, letY, letY, letX, letYi, letYi])) :=
  acEquiv_of_checkAtomicSegments (maxRel := 19) (maxTot := 28) (segs := segs_x1_b4) rfl

private def segs_x4_b2 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .invFirst, .conjFirstGen letYi, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .invFirst, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .mulSecondByFirst, .conjSecondGen letYi, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .mulFirstBySecond, .conjFirstGen letXi],
   ([letX, letY, letXi, letY, letX, letYi, letYi, letXi, letYi, letXi, letYi], [letY, letX, letY, letX, letYi, letXi, letYi, letXi, letYi, letXi])),
  ([.mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .invSecond, .mulFirstBySecond, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .invSecond, .conjSecondGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .mulFirstBySecond, .conjFirstGen letX],
   ([letYi, letYi, letYi, letXi, letY, letX, letX, letY, letXi, letYi, letYi, letYi, letXi, letY, letY, letY], [letYi, letYi, letXi, letY, letY, letY, letX])),
  ([.conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letY, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .invFirst, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY],
   ([letX, letX, letX, letY, letXi, letXi, letYi], [letXi, letY, letX, letX, letX, letY, letX, letY, letXi, letYi, letYi])),
  ([.conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .invFirst, .conjFirstGen letX, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letY, .invFirst, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst],
   ([letXi, letYi, letXi, letYi, letXi, letYi, letX, letY, letX, letY], [letX, letX, letYi, letXi, letY, letXi, letYi, letX, letY, letX, letY])),
  ([.conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .invSecond, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .mulFirstBySecond, .conjFirstGen letY, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .invSecond, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX],
   ([letYi, letX, letY, letY, letY, letXi, letXi, letYi, letXi], [letXi, letXi, letYi, letX, letX, letY, letXi])),
  ([.conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letYi, .invFirst, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY],
   ([letX, letX, letX, letY, letXi, letYi, letXi, letXi, letYi, letXi, letYi], [letXi, letY, letX, letY, letX, letY, letX, letYi, letXi, letYi])),
  ([.conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .invSecond, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .mulSecondByFirst, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .conjSecondGen letX],
   ([letXi, letYi, letX, letY, letX, letYi, letXi, letYi, letXi, letY, letX, letX, letY], [letXi, letYi, letXi, letY, letX, letX, letY, letX, letX, letY, letX, letYi, letXi])),
  ([.conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .conjSecondGen letX, .conjSecondGen letY, .mulFirstBySecond, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .conjSecondGen letX],
   ([letX, letY, letX, letYi, letXi, letXi, letXi, letXi, letYi, letX], [letXi, letYi, letX, letY, letX, letX, letY, letXi, letYi, letXi, letXi, letYi, letXi])),
  ([.conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .invFirst, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi],
   ([letX, letX, letX, letX, letY, letXi, letYi, letXi, letXi, letY], [letX, letY, letXi, letYi, letXi, letY, letXi, letXi, letYi, letX, letX, letX, letX, letY, letXi, letYi, letXi])),
  ([.conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .invFirst, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX],
   ([letX, letX, letY, letX, letYi, letXi, letXi, letXi, letXi, letYi], [letXi, letXi, letYi, letXi, letY, letX, letX, letX, letX, letY, letX, letYi, letXi, letY, letXi])),
  ([.conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .mulFirstBySecond, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjSecondGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi],
   ([letYi, letX, letY, letXi, letYi, letX, letX, letYi, letX, letY, letXi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY])),
  ([.mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .mulFirstBySecond, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .invSecond, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX],
   ([letXi, letYi, letX, letX, letX, letX, letX, letYi, letXi, letY, letXi, letXi, letXi, letXi, letY], [letXi, letY, letXi, letXi, letXi, letXi, letY, letX, letX, letYi, letXi, letXi])),
  ([.conjSecondGen letX, .conjSecondGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX],
   ([letX, letX, letYi, letXi, letY, letXi, letXi, letXi, letXi, letY, letXi, letYi, letX, letX, letX], [letY, letX, letYi, letXi, letY, letXi, letXi, letYi, letXi, letY, letXi, letXi, letXi, letXi, letXi])),
  ([.conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .invFirst, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi],
   ([letYi, letX, letX, letX, letX, letX, letYi, letX, letX, letY, letX, letX], [letXi, letY, letXi, letXi, letYi, letX, letY, letX, letX, letX, letYi])),
  ([.conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .invFirst, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX],
   ([letYi, letXi, letXi, letY, letXi, letXi, letY, letXi, letXi, letY, letXi, letXi, letYi], [letX, letY, letXi, letXi, letY, letXi, letXi, letYi, letX, letX, letYi, letX, letX])),
  ([.conjFirstGen letY, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letXi, .invSecond, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi],
   ([letXi, letXi, letY, letXi, letXi, letYi, letX, letYi, letX, letX, letYi, letXi, letY, letX, letY], [letX, letYi, letXi, letY, letY, letX, letYi, letX, letX, letYi, letXi, letY, letX, letX, letYi, letX])),
  ([.conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .invFirst, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .invSecond],
   ([letXi, letXi, letY, letXi, letYi, letYi, letX, letX, letY, letXi, letXi, letY, letXi, letYi, letX, letY], [letYi, letX, letX, letYi, letXi, letXi, letY, letY, letY, letX, letYi, letX, letX, letYi, letXi])),
  ([.conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjSecondGen letY, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .invFirst, .conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX],
   ([letY, letXi, letYi, letX, letX, letY, letXi, letXi, letYi, letX, letX, letY, letXi, letXi], [letYi, letX, letX, letYi, letXi, letXi, letY, letY, letX, letX, letY, letXi, letXi, letYi, letX])),
  ([.conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .invSecond, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .invSecond],
   ([letX, letX, letYi, letXi, letXi, letXi, letYi, letX, letX, letY, letXi, letXi, letY], [letX, letX, letX, letY, letY, letXi, letXi, letYi])),
  ([.conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .invSecond, .conjSecondGen letXi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi],
   ([letXi, letYi, letYi, letXi, letY, letX, letY], [letXi, letXi, letY, letX, letYi, letXi, letYi, letYi, letXi, letXi, letY])),
  ([.conjSecondGen letX, .conjSecondGen letX, .conjFirstGen letX, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letX, .invFirst, .conjFirstGen letYi, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY],
   ([letYi, letXi, letYi, letX, letY, letY, letX], [letYi, letX, letY, letXi, letXi, letXi, letYi, letYi, letX, letY])),
  ([.conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .invSecond, .mulFirstBySecond],
   ([letYi, letX, letY, letY, letX, letYi, letXi, letXi, letY, letY, letXi, letXi, letYi, letXi], [letXi, letY, letY, letXi, letXi, letYi, letXi])),
  ([.invSecond, .invFirst, .invSecond, .mulSecondByFirst, .invSecond, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letY, .conjSecondGen letY],
   ([letX, letX, letY, letX, letX, letYi, letYi], [letX, letY, letY, letX, letYi, letXi, letYi]))
]

private lemma acEquiv_segs_x4_b2 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letY, letY, letXi, letYi, letYi])) (evalPair ([letX, letX, letY, letX, letX, letYi, letYi], [letX, letY, letY, letX, letYi, letXi, letYi])) :=
  acEquiv_of_checkAtomicSegments (maxRel := 30) (maxTot := 45) (segs := segs_x4_b2) rfl


private lemma fg_pow_two (a : FreeGroup (Fin 2)) : a ^ 2 = a * a := by
  exact pow_two a

private lemma fg_pow_three (a : FreeGroup (Fin 2)) : a ^ 3 = a * a * a := by
  change a ^ 2 * a = a * a * a; rw [pow_two]

private lemma fg_pow_four (a : FreeGroup (Fin 2)) : a ^ 4 = a * a * a * a := by
  change a ^ 3 * a = a * a * a * a; rw [fg_pow_three]

private lemma fg_pow_five (a : FreeGroup (Fin 2)) : a ^ 5 = a * a * a * a * a := by
  change a ^ 4 * a = a * a * a * a * a; rw [fg_pow_four]

local macro "close_eval_pair" : tactic => `(tactic| (
  funext i; fin_cases i <;>
    (try dsimp only [evalPair, applyAut, length14CensusX1, length14CensusX1Block2,
      length14CensusX1Block3, length14CensusX1Block4, length14CensusX3Block2,
      length14CensusX4Block2]) <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      evalWord_cons_letX, evalWord_cons_letXi, evalWord_cons_letY, evalWord_cons_letYi,
      evalWord_nil, MulAut.mul_apply, MulAut.one_apply, map_pow, map_mul, map_inv, map_one,
      fg_pow_two, fg_pow_three, fg_pow_four, fg_pow_five,
      autSwap_genX, autSwap_genY, autInvertX_genX, autInvertX_genY,
      autInvertY_genX, autInvertY_genY, autTransvectionX_genX, autTransvectionX_genY,
      autTransvectionX_inv_genX, autTransvectionX_inv_genY,
      autTransvectionY_genX, autTransvectionY_genY,
      autTransvectionY_inv_genX, autTransvectionY_inv_genY,
      mul_inv_rev, inv_inv, inv_one, one_mul, mul_one, mul_assoc,
      inv_mul_cancel, mul_inv_cancel, inv_mul_cancel_left, mul_inv_cancel_left]))

private lemma evalPair_x1_eq : evalPair ([letX, letX, letX, letX, letY, letY, letY], [letX, letY, letX, letY, letY, letX, letYi]) = length14CensusX1 := by
  close_eval_pair

lemma acEquiv_autTransvectionX_length14CensusX1 :
    ACEquiv (applyAut autTransvectionX length14CensusX1) length14CensusX1 := by
  have h1 := acEquiv_segs_x1_tx
  rw [evalPair_x1_eq] at h1
  have h2 : evalPair ([letX, letY, letX, letY, letX, letY, letX, letY, letY, letY, letY], [letX, letY, letY, letX, letY, letY, letY, letX]) = applyAut autTransvectionX length14CensusX1 := by
    close_eval_pair
  rw [h2] at h1
  exact h1.symm

lemma acEquiv_autSwap_length14CensusX1 :
    ACEquiv (applyAut autSwap length14CensusX1) length14CensusX1 := by
  have h1 := acEquiv_segs_x1_sw
  rw [evalPair_x1_eq] at h1
  have h2 : evalPair ([letY, letY, letY, letY, letX, letX, letX], [letY, letX, letY, letX, letX, letY, letXi]) = applyAut autSwap length14CensusX1 := by
    close_eval_pair
  rw [h2] at h1
  exact h1.symm

/-- Full `Aut(F₂)`-invariance of `length14CensusX1`:
every automorphism `φ : MulAut (FreeGroup (Fin 2))` stabilizes `length14CensusX1` up to
elementary Andrews–Curtis moves. -/
theorem acEquiv_autF2_length14CensusX1 (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ length14CensusX1) length14CensusX1 := by
  refine acEquiv_autF2_of_nielsenAutF2 ?_ φ
  intro ψ hψ
  exact acEquiv_of_nielsenAutF2_of_swap
    acEquiv_autTransvectionX_length14CensusX1
    acEquiv_autSwap_length14CensusX1
    hψ

/-- Literal `ACEquiv` collapse of `X1` Block 2 (and all its `Aut(F₂)` images) into `X1`. -/
theorem collapse_X1_block2_autF2 (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ length14CensusX1Block2) length14CensusX1 := by
  have hBase := acEquiv_segs_x1_b2
  rw [evalPair_x1_eq] at hBase
  have hEq : evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letY, letXi, letY, letX, letYi, letYi]) = length14CensusX1Block2 := by
    close_eval_pair
  rw [hEq] at hBase
  exact (acEquiv_applyAut φ hBase.symm).trans (acEquiv_autF2_length14CensusX1 φ)

/-- Literal `ACEquiv` collapse of `X1` Block 3 (and all its `Aut(F₂)` images) into `X1`. -/
theorem collapse_X1_block3_autF2 (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ length14CensusX1Block3) length14CensusX1 := by
  have hBase := acEquiv_segs_x1_b3
  rw [evalPair_x1_eq] at hBase
  have hEq : evalPair ([letX, letX, letY, letXi, letYi, letXi, letY], [letX, letY, letXi, letY, letX, letYi, letYi]) = length14CensusX1Block3 := by
    close_eval_pair
  rw [hEq] at hBase
  exact (acEquiv_applyAut φ hBase.symm).trans (acEquiv_autF2_length14CensusX1 φ)

/-- Literal `ACEquiv` collapse of `X1` Block 4 (`AABaB, ABBBBBAbb`) and all its `Aut(F₂)` images
into `X1`. -/
theorem collapse_X1_block4_autF2 (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ length14CensusX1Block4) length14CensusX1 := by
  have hBase := acEquiv_segs_x1_b4
  rw [evalPair_x1_eq] at hBase
  have hEq : evalPair ([letX, letX, letY, letXi, letY], [letX, letY, letY, letY, letY, letY, letX, letYi, letYi]) = length14CensusX1Block4 := by
    close_eval_pair
  rw [hEq] at hBase
  exact (acEquiv_applyAut φ hBase.symm).trans (acEquiv_autF2_length14CensusX1 φ)

/-- `twistedBSTower 2 1 3 1` is `ACEquiv` to `length14CensusX1`, and hence unconditionally
`MulAut (FreeGroup (Fin 2))`-invariant! -/
theorem acEquiv_twistedBSTower_two_one_length14CensusX1 :
    ACEquiv (twistedBSTower 2 1 3 1) length14CensusX1 := by
  have hSw : ACEquiv (twistedBSTower 2 1 3 1) (applyAut autSwap length14CensusX1Block4) := by
    have ha := acEquiv_swap_pair (twistedBSRelator 2 3) (twistedBSRelatorY 1 1)
    have hT : applyAut autSwap length14CensusX1Block4 =
        ![autSwap (genX ^ 2 * genY * genX⁻¹ * genY),
          autSwap (genX * genY ^ 5 * genX * genY⁻¹ ^ 2)] :=
      applyAut_pair autSwap rfl rfl
    rw [hT]
    have hb0 : twistedBSRelatorY 1 1 = autSwap (genX ^ 2 * genY * genX⁻¹ * genY) := by
      dsimp only [twistedBSRelatorY]
      have h11 : (1 : ℤ) + 1 = 2 := rfl
      rw [h11, zpow_one]
      simp only [zpow_ofNat, map_pow, map_mul, map_inv, autSwap_genX, autSwap_genY]
    rw [hb0] at ha
    have hb1 :
        ACEquiv ![autSwap (genX ^ 2 * genY * genX⁻¹ * genY), twistedBSRelator 2 3]
          ![autSwap (genX ^ 2 * genY * genX⁻¹ * genY),
            autSwap (genX * genY ^ 5 * genX * genY⁻¹ ^ 2)] :=
      acEquiv_conj_slot1 _ _ genY (by
        dsimp only [twistedBSRelator]
        have h23 : (2 : ℤ) + 3 = 5 := rfl
        rw [h23]
        simp only [zpow_ofNat, map_pow, map_mul, map_inv, autSwap_genX, autSwap_genY]
        group)
    exact ha.trans hb1
  exact hSw.trans (collapse_X1_block4_autF2 autSwap)

theorem acEquiv_autF2_twistedBSTower_two_one (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (twistedBSTower 2 1 3 1)) (twistedBSTower 2 1 3 1) :=
  (acEquiv_applyAut φ acEquiv_twistedBSTower_two_one_length14CensusX1).trans
    ((acEquiv_autF2_length14CensusX1 φ).trans
      acEquiv_twistedBSTower_two_one_length14CensusX1.symm)

/-- Literal `ACEquiv` collapse of the non-Miller–Schupp `X4` block (`AABAAbb, ABBAbab`) and all
its `Aut(F₂)` images into `solitarBurnsMacedonska 2 2` (class `14_2`). -/
theorem collapse_X4_nonMS_block_autF2 (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ length14CensusX4Block2) (solitarBurnsMacedonska 2 2) := by
  have hSeg := acEquiv_segs_x4_b2
  have hDst : evalPair ([letX, letX, letY, letX, letX, letYi, letYi], [letX, letY, letY, letX, letYi, letXi, letYi]) = length14CensusX4Block2 := by
    close_eval_pair
  rw [hDst] at hSeg
  have hSrc : ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letY, letY, letXi, letYi, letYi])) (solitarBurnsMacedonska 2 2) := by
    have hEq : evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letY, letY, letXi, letYi, letYi]) =
        ![genX ^ 3 * genY * genX⁻¹ ^ 2 * genY⁻¹, genX * genY ^ 3 * genX⁻¹ * genY⁻¹ ^ 2] := by
      close_eval_pair
    rw [hEq]
    have hs := acEquiv_swap_pair
      (genX ^ 3 * genY * genX⁻¹ ^ 2 * genY⁻¹)
      (genX * genY ^ 3 * genX⁻¹ * genY⁻¹ ^ 2)
    have hT : applyAut autInvertY (solitarBurnsMacedonska 2 2) =
        ![autInvertY (baumslagSolitarRelator 2), autInvertY (baumslagSolitarRelatorY 2)] :=
      applyAut_pair autInvertY rfl rfl
    have hc0 :
        ACEquiv
          ![genX * genY ^ 3 * genX⁻¹ * genY⁻¹ ^ 2, genX ^ 3 * genY * genX⁻¹ ^ 2 * genY⁻¹]
          ![autInvertY (baumslagSolitarRelator 2), genX ^ 3 * genY * genX⁻¹ ^ 2 * genY⁻¹] :=
      acEquiv_conj_slot0 _ _ (genY⁻¹ ^ 3 * genX⁻¹) (by
        dsimp only [baumslagSolitarRelator]
        have h23 : (2 : ℤ) + 1 = 3 := rfl
        rw [h23]
        simp only [zpow_ofNat, map_mul, map_inv, map_pow, autInvertY_genX, autInvertY_genY]
        group)
    have hi1 :
        ACEquiv
          ![autInvertY (baumslagSolitarRelator 2), genX ^ 3 * genY * genX⁻¹ ^ 2 * genY⁻¹]
          (applyAut autInvertY (solitarBurnsMacedonska 2 2)) := by
      rw [hT]
      exact acEquiv_inv_slot1 _ _ (by
        dsimp only [baumslagSolitarRelatorY]
        have h23 : (2 : ℤ) + 1 = 3 := rfl
        rw [h23]
        simp only [zpow_ofNat, map_mul, map_inv, map_pow, autInvertY_genX, autInvertY_genY]
        group)
    exact hs.trans (hc0.trans (hi1.trans (acEquiv_autF2_solitarBurnsMacedonska_diag 2 autInvertY)))
  have hBase : ACEquiv length14CensusX4Block2 (solitarBurnsMacedonska 2 2) :=
    hSeg.symm.trans hSrc
  exact (acEquiv_applyAut φ hBase).trans (acEquiv_autF2_solitarBurnsMacedonska_diag 2 φ)

private def segs_x3q_0 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY],
   ([letXi, letXi, letYi, letX, letX, letY, letY], [letXi, letYi, letXi, letY, letY, letX, letYi]))
]

private lemma x3q_step_0 :
    ACEquiv (evalPair ([letX, letX, letY, letY, letXi, letXi, letYi], [letX, letY, letX, letY, letXi, letYi, letYi])) (applyAut ((autInvertX * autInvertY)) (evalPair ([letX, letX, letY, letXi, letXi, letYi, letYi], [letX, letY, letX, letYi, letYi, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letY, letXi, letXi, letYi], [letX, letY, letX, letY, letXi, letYi, letYi])) (evalPair ([letXi, letXi, letYi, letX, letX, letY, letY], [letXi, letYi, letXi, letY, letY, letX, letYi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 7) (maxTot := 14) (segs := segs_x3q_0) rfl
  have h2 : evalPair ([letXi, letXi, letYi, letX, letX, letY, letY], [letXi, letYi, letXi, letY, letY, letX, letYi]) = applyAut ((autInvertX * autInvertY)) (evalPair ([letX, letX, letY, letXi, letXi, letYi, letYi], [letX, letY, letX, letYi, letYi, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_1 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letYi, .invSecond, .mulFirstBySecond, .invSecond, .invFirst, .invSecond, .mulSecondByFirst, .invSecond, .mulFirstBySecond, .invFirst, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letYi],
   ([letYi, letXi, letYi, letXi, letYi, letX, letY, letY, letY], [letYi, letXi, letYi, letXi, letYi, letXi, letY, letY, letX, letX, letY, letY]))
]

private lemma x3q_step_1 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letXi, letYi, letYi], [letX, letY, letX, letYi, letYi, letXi, letY])) (applyAut ((autTransvectionX * (autInvertY * autInvertX))) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letYi, letXi, letY, letXi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letXi, letYi, letYi], [letX, letY, letX, letYi, letYi, letXi, letY])) (evalPair ([letYi, letXi, letYi, letXi, letYi, letX, letY, letY, letY], [letYi, letXi, letYi, letXi, letYi, letXi, letY, letY, letX, letX, letY, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 17) (maxTot := 27) (segs := segs_x3q_1) rfl
  have h2 : evalPair ([letYi, letXi, letYi, letXi, letYi, letX, letY, letY, letY], [letYi, letXi, letYi, letXi, letYi, letXi, letY, letY, letX, letX, letY, letY]) = applyAut ((autTransvectionX * (autInvertY * autInvertX))) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letYi, letXi, letY, letXi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_2 : List (List AtomicMove × WordPair) := [
  ([.invFirst, .conjFirstGen letYi, .mulSecondByFirst, .invFirst, .conjFirstGen letY, .invSecond, .conjSecondGen letY],
   ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letY, letXi, letXi, letXi, letYi]))
]

private lemma x3q_step_2 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letYi, letXi, letY, letXi, letYi])) (applyAut (1) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letY, letXi, letXi, letXi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letYi, letXi, letY, letXi, letYi])) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letY, letXi, letXi, letXi, letYi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 9) (maxTot := 15) (segs := segs_x3q_2) rfl
  have h2 : evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letY, letXi, letXi, letXi, letYi]) = applyAut (1) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letY, letXi, letXi, letXi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_3 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .invFirst, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .invFirst, .invSecond, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi],
   ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letYi, letYi, letXi, letY]))
]

private lemma x3q_step_3 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letY, letXi, letXi, letXi, letYi])) (applyAut (1) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letYi, letYi, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letY, letXi, letXi, letXi, letYi])) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letYi, letYi, letXi, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 15) (maxTot := 21) (segs := segs_x3q_3) rfl
  have h2 : evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letYi, letYi, letXi, letY]) = applyAut (1) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letYi, letYi, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_4 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .invFirst, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letX, .invSecond, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi],
   ([letY, letY, letX, letYi, letXi, letXi], [letY, letY, letXi, letY, letY, letXi, letXi, letYi, letX]))
]

private lemma x3q_step_4 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letYi, letYi, letXi, letY])) (applyAut (autSwap) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letYi, letX, letX, letYi, letYi, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letYi, letYi, letXi, letY])) (evalPair ([letY, letY, letX, letYi, letXi, letXi], [letY, letY, letXi, letY, letY, letXi, letXi, letYi, letX])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 15) (maxTot := 21) (segs := segs_x3q_4) rfl
  have h2 : evalPair ([letY, letY, letX, letYi, letXi, letXi], [letY, letY, letXi, letY, letY, letXi, letXi, letYi, letX]) = applyAut (autSwap) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letYi, letX, letX, letYi, letYi, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_5 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .invFirst, .conjFirstGen letYi, .conjFirstGen letYi, .mulSecondByFirst, .conjSecondGen letY, .conjSecondGen letY, .invSecond, .mulFirstBySecond, .invSecond, .invFirst, .invSecond, .mulSecondByFirst, .invSecond, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .invSecond, .conjSecondGen letY],
   ([letXi, letXi, letXi, letY, letX, letX, letYi, letX, letX, letX, letYi], [letYi, letX, letX, letY, letXi, letYi]))
]

private lemma x3q_step_5 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letYi, letX, letX, letYi, letYi, letXi, letY])) (applyAut ((autTransvectionY⁻¹ * (autTransvectionY⁻¹ * (autTransvectionY⁻¹ * autInvertX)))) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letXi, letY, letX, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letYi, letX, letX, letYi, letYi, letXi, letY])) (evalPair ([letXi, letXi, letXi, letY, letX, letX, letYi, letX, letX, letX, letYi], [letYi, letX, letX, letY, letXi, letYi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 17) (maxTot := 28) (segs := segs_x3q_5) rfl
  have h2 : evalPair ([letXi, letXi, letXi, letY, letX, letX, letYi, letX, letX, letX, letYi], [letYi, letX, letX, letY, letXi, letYi]) = applyAut ((autTransvectionY⁻¹ * (autTransvectionY⁻¹ * (autTransvectionY⁻¹ * autInvertX)))) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letXi, letY, letX, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_6 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjFirstGen letXi, .conjFirstGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letXi],
   ([letX, letYi, letX, letYi, letYi, letX, letY], [letX, letYi, letXi, letXi, letY, letX, letYi, letX, letX]))
]

private lemma x3q_step_6 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letXi, letY, letX, letYi])) (applyAut ((autTransvectionX⁻¹ * (autInvertY * autTransvectionY⁻¹))) (evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letY, letY, letXi, letYi, letX, letYi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letXi, letY, letX, letYi])) (evalPair ([letX, letYi, letX, letYi, letYi, letX, letY], [letX, letYi, letXi, letXi, letY, letX, letYi, letX, letX])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 17) (maxTot := 26) (segs := segs_x3q_6) rfl
  have h2 : evalPair ([letX, letYi, letX, letYi, letYi, letX, letY], [letX, letYi, letXi, letXi, letY, letX, letYi, letX, letX]) = applyAut ((autTransvectionX⁻¹ * (autInvertY * autTransvectionY⁻¹))) (evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letY, letY, letXi, letYi, letX, letYi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_7 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjFirstGen letX, .conjFirstGen letY, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY],
   ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letX, letX, letYi, letYi, letX, letY, letXi, letYi]))
]

private lemma x3q_step_7 :
    ACEquiv (evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letY, letY, letXi, letYi, letX, letYi, letYi])) (applyAut (1) (evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letX, letX, letYi, letYi, letX, letY, letXi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letY, letY, letXi, letYi, letX, letYi, letYi])) (evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letX, letX, letYi, letYi, letX, letY, letXi, letYi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 15) (maxTot := 22) (segs := segs_x3q_7) rfl
  have h2 : evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letX, letX, letYi, letYi, letX, letY, letXi, letYi]) = applyAut (1) (evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letX, letX, letYi, letYi, letX, letY, letXi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_8 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letX, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letY, .invSecond, .mulFirstBySecond, .invSecond, .invFirst, .invSecond, .mulSecondByFirst, .invSecond, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjSecondGen letX, .conjSecondGen letY],
   ([letX, letX, letY, letXi, letXi, letXi, letY, letX, letYi, letXi, letY, letXi, letXi], [letX, letX, letY, letXi, letXi, letY, letX, letYi, letXi, letY, letXi, letYi]))
]

private lemma x3q_step_8 :
    ACEquiv (evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letX, letX, letYi, letYi, letX, letY, letXi, letYi])) (applyAut ((autTransvectionY⁻¹ * autTransvectionY⁻¹)) (evalPair ([letX, letX, letY, letXi, letY, letX, letYi, letXi, letY], [letX, letX, letY, letY, letX, letYi, letXi, letY, letXi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letX, letYi, letXi, letYi], [letX, letX, letX, letYi, letYi, letX, letY, letXi, letYi])) (evalPair ([letX, letX, letY, letXi, letXi, letXi, letY, letX, letYi, letXi, letY, letXi, letXi], [letX, letX, letY, letXi, letXi, letY, letX, letYi, letXi, letY, letXi, letYi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 21) (maxTot := 33) (segs := segs_x3q_8) rfl
  have h2 : evalPair ([letX, letX, letY, letXi, letXi, letXi, letY, letX, letYi, letXi, letY, letXi, letXi], [letX, letX, letY, letXi, letXi, letY, letX, letYi, letXi, letY, letXi, letYi]) = applyAut ((autTransvectionY⁻¹ * autTransvectionY⁻¹)) (evalPair ([letX, letX, letY, letXi, letY, letX, letYi, letXi, letY], [letX, letX, letY, letY, letX, letYi, letXi, letY, letXi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_9 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjSecondGen letXi, .mulFirstBySecond, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjSecondGen letXi],
   ([letY, letX, letY, letY, letX, letYi, letXi, letXi, letY, letX, letX], [letY, letY, letX, letYi, letXi, letY, letXi, letYi, letX, letX]))
]

private lemma x3q_step_9 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letX, letYi, letXi, letY], [letX, letX, letY, letY, letX, letYi, letXi, letY, letXi, letYi])) (applyAut ((autTransvectionY * (autInvertX * autSwap))) (evalPair ([letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi], [letX, letY, letX, letYi, letXi, letY, letX, letY, letXi, letYi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letX, letYi, letXi, letY], [letX, letX, letY, letY, letX, letYi, letXi, letY, letXi, letYi])) (evalPair ([letY, letX, letY, letY, letX, letYi, letXi, letXi, letY, letX, letX], [letY, letY, letX, letYi, letXi, letY, letXi, letYi, letX, letX])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 19) (maxTot := 29) (segs := segs_x3q_9) rfl
  have h2 : evalPair ([letY, letX, letY, letY, letX, letYi, letXi, letXi, letY, letX, letX], [letY, letY, letX, letYi, letXi, letY, letXi, letYi, letX, letX]) = applyAut ((autTransvectionY * (autInvertX * autSwap))) (evalPair ([letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi], [letX, letY, letX, letYi, letXi, letY, letX, letY, letXi, letYi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1


private lemma x3q_step_10 :
    ACEquiv (evalPair ([letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi], [letX, letY, letX, letYi, letXi, letY, letX, letY, letXi, letYi, letYi])) (applyAut (1) (evalPair ([letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi], [letX, letY, letX, letYi, letXi, letY, letX, letY, letXi, letYi, letYi]))) := by
  have h2 : evalPair ([letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi], [letX, letY, letX, letYi, letXi, letY, letX, letY, letXi, letYi, letYi]) = applyAut (1) (evalPair ([letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi], [letX, letY, letX, letYi, letXi, letY, letX, letY, letXi, letYi, letYi])) := by
    close_eval_pair
  rw [h2]; exact ACEquiv.refl _

private def segs_x3q_11 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .invSecond, .mulFirstBySecond, .invSecond, .invFirst, .invSecond, .mulSecondByFirst, .invSecond, .mulFirstBySecond, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .conjFirstGen letYi, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY],
   ([letX, letX, letX, letY, letX, letX, letYi, letXi, letY], [letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi]))
]

private lemma x3q_step_11 :
    ACEquiv (evalPair ([letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi], [letX, letY, letX, letYi, letXi, letY, letX, letY, letXi, letYi, letYi])) (applyAut (1) (evalPair ([letX, letX, letX, letY, letX, letX, letYi, letXi, letY], [letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi], [letX, letY, letX, letYi, letXi, letY, letX, letY, letXi, letYi, letYi])) (evalPair ([letX, letX, letX, letY, letX, letX, letYi, letXi, letY], [letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 19) (maxTot := 29) (segs := segs_x3q_11) rfl
  have h2 : evalPair ([letX, letX, letX, letY, letX, letX, letYi, letXi, letY], [letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi]) = applyAut (1) (evalPair ([letX, letX, letX, letY, letX, letX, letYi, letXi, letY], [letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_12 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX],
   ([letX, letX, letYi, letXi, letY, letX, letX, letX, letY], [letX, letX, letX, letYi, letX, letY, letXi, letYi, letXi, letXi, letY, letXi, letYi, letXi, letXi, letXi]))
]

private lemma x3q_step_12 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letX, letX, letYi, letXi, letY], [letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi])) (applyAut ((autInvertY * (autTransvectionY⁻¹ * (autTransvectionY⁻¹ * autTransvectionY⁻¹)))) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letX, letYi, letXi, letY, letXi, letXi, letYi, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letX, letY, letX, letX, letYi, letXi, letY], [letX, letX, letY, letX, letYi, letXi, letY, letY, letX, letYi])) (evalPair ([letX, letX, letYi, letXi, letY, letX, letX, letX, letY], [letX, letX, letX, letYi, letX, letY, letXi, letYi, letXi, letXi, letY, letXi, letYi, letXi, letXi, letXi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 16) (maxTot := 25) (segs := segs_x3q_12) rfl
  have h2 : evalPair ([letX, letX, letYi, letXi, letY, letX, letX, letX, letY], [letX, letX, letX, letYi, letX, letY, letXi, letYi, letXi, letXi, letY, letXi, letYi, letXi, letXi, letXi]) = applyAut ((autInvertY * (autTransvectionY⁻¹ * (autTransvectionY⁻¹ * autTransvectionY⁻¹)))) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letX, letYi, letXi, letY, letXi, letXi, letYi, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_13 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjFirstGen letY, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi],
   ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY]))
]

private lemma x3q_step_13 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letX, letYi, letXi, letY, letXi, letXi, letYi, letXi, letY])) (applyAut (1) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letY, letX, letYi, letXi, letY, letXi, letXi, letYi, letXi, letY])) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 19) (maxTot := 25) (segs := segs_x3q_13) rfl
  have h2 : evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY]) = applyAut (1) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1


private lemma x3q_step_14 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY])) (applyAut (1) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY]))) := by
  have h2 : evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY]) = applyAut (1) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY])) := by
    close_eval_pair
  rw [h2]; exact ACEquiv.refl _

private def segs_x3q_15 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .invFirst, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .invFirst, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjFirstGen letY, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi],
   ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letY, letY, letXi, letYi, letXi, letY]))
]

private lemma x3q_step_15 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY])) (applyAut (1) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letY, letY, letXi, letYi, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letX, letY, letXi, letXi, letYi, letXi, letY])) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letY, letY, letXi, letYi, letXi, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 17) (maxTot := 23) (segs := segs_x3q_15) rfl
  have h2 : evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letY, letY, letXi, letYi, letXi, letY]) = applyAut (1) (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letY, letY, letXi, letYi, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_16 : List (List AtomicMove × WordPair) := [
  ([.invFirst, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .invSecond, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX],
   ([letXi, letXi, letY, letY, letX, letYi], [letXi, letXi, letYi, letX, letY, letX, letYi, letYi, letX, letY, letXi]))
]

private lemma x3q_step_16 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letY, letY, letXi, letYi, letXi, letY])) (applyAut ((autTransvectionY⁻¹ * autInvertX)) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letXi, letY, letXi, letYi, letX, letYi, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letYi, letYi], [letX, letX, letX, letYi, letXi, letY, letY, letXi, letYi, letXi, letY])) (evalPair ([letXi, letXi, letY, letY, letX, letYi], [letXi, letXi, letYi, letX, letY, letX, letYi, letYi, letX, letY, letXi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 11) (maxTot := 17) (segs := segs_x3q_16) rfl
  have h2 : evalPair ([letXi, letXi, letY, letY, letX, letYi], [letXi, letXi, letYi, letX, letY, letX, letYi, letYi, letX, letY, letXi]) = applyAut ((autTransvectionY⁻¹ * autInvertX)) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letXi, letY, letXi, letYi, letX, letYi, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_17 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letY, .invFirst, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .invFirst, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letY, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi],
   ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY]))
]

private lemma x3q_step_17 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letXi, letY, letXi, letYi, letX, letYi, letXi, letY])) (applyAut (1) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letXi, letY, letXi, letYi, letX, letYi, letXi, letY])) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 19) (maxTot := 26) (segs := segs_x3q_17) rfl
  have h2 : evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY]) = applyAut (1) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1


private lemma x3q_step_18 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY])) (applyAut (1) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY]))) := by
  have h2 : evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY]) = applyAut (1) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY])) := by
    close_eval_pair
  rw [h2]; exact ACEquiv.refl _

private def segs_x3q_19 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjFirstGen letY],
   ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY]))
]

private lemma x3q_step_19 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY])) (applyAut (1) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letX, letYi, letYi, letXi, letYi, letXi, letY])) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 12) (maxTot := 19) (segs := segs_x3q_19) rfl
  have h2 : evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY]) = applyAut (1) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1


private lemma x3q_step_20 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY])) (applyAut (1) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY]))) := by
  have h2 : evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY]) = applyAut (1) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY])) := by
    close_eval_pair
  rw [h2]; exact ACEquiv.refl _

private def segs_x3q_21 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letYi, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjFirstGen letY, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letY],
   ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letY, letX, letY, letXi, letY, letX, letYi, letYi, letXi, letYi]))
]

private lemma x3q_step_21 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY])) (applyAut (1) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letY, letX, letY, letXi, letY, letX, letYi, letYi, letXi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letX, letYi, letYi, letXi, letYi, letX, letY, letXi, letY])) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letY, letX, letY, letXi, letY, letX, letYi, letYi, letXi, letYi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 13) (maxTot := 20) (segs := segs_x3q_21) rfl
  have h2 : evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letY, letX, letY, letXi, letY, letX, letYi, letYi, letXi, letYi]) = applyAut (1) (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letY, letX, letY, letXi, letY, letX, letYi, letYi, letXi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_22 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .invSecond],
   ([letY, letXi, letYi, letX, letX, letY, letXi], [letY, letX, letY, letY, letXi, letYi, letX, letYi, letXi, letYi, letXi]))
]

private lemma x3q_step_22 :
    ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letY, letX, letY, letXi, letY, letX, letYi, letYi, letXi, letYi])) (applyAut ((autTransvectionY * (autInvertX * autSwap))) (evalPair ([letX, letY, letXi, letYi, letYi, letX, letY, letY], [letX, letX, letY, letX, letY, letXi, letYi, letYi, letXi, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letY, letXi, letY, letXi, letYi], [letX, letY, letX, letY, letXi, letY, letX, letYi, letYi, letXi, letYi])) (evalPair ([letY, letXi, letYi, letX, letX, letY, letXi], [letY, letX, letY, letY, letXi, letYi, letX, letYi, letXi, letYi, letXi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 11) (maxTot := 18) (segs := segs_x3q_22) rfl
  have h2 : evalPair ([letY, letXi, letYi, letX, letX, letY, letXi], [letY, letX, letY, letY, letXi, letYi, letX, letYi, letXi, letYi, letXi]) = applyAut ((autTransvectionY * (autInvertX * autSwap))) (evalPair ([letX, letY, letXi, letYi, letYi, letX, letY, letY], [letX, letX, letY, letX, letY, letXi, letYi, letYi, letXi, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_23 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letXi, .invFirst, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .invSecond, .mulFirstBySecond, .invSecond, .invFirst, .invSecond, .mulSecondByFirst, .invSecond, .mulFirstBySecond, .invFirst, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letY, .invSecond, .conjSecondGen letYi],
   ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letXi, letYi, letYi, letX, letY, letY]))
]

private lemma x3q_step_23 :
    ACEquiv (evalPair ([letX, letY, letXi, letYi, letYi, letX, letY, letY], [letX, letX, letY, letX, letY, letXi, letYi, letYi, letXi, letXi, letY])) (applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letXi, letYi, letYi, letX, letY, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letY, letXi, letYi, letYi, letX, letY, letY], [letX, letX, letY, letX, letY, letXi, letYi, letYi, letXi, letXi, letY])) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letXi, letYi, letYi, letX, letY, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 19) (maxTot := 27) (segs := segs_x3q_23) rfl
  have h2 : evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letXi, letYi, letYi, letX, letY, letY]) = applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letXi, letYi, letYi, letX, letY, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_24 : List (List AtomicMove × WordPair) := [
  ([.invFirst, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .invSecond, .conjSecondGen letY, .conjSecondGen letY],
   ([letXi, letXi, letXi, letY, letX, letX, letYi], [letXi, letY, letY, letX, letYi, letXi, letYi, letYi]))
]

private lemma x3q_step_24 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letXi, letYi, letYi, letX, letY, letY])) (applyAut (autInvertX) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letY, letXi, letYi, letX, letYi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letXi, letYi, letYi, letX, letY, letY])) (evalPair ([letXi, letXi, letXi, letY, letX, letX, letYi], [letXi, letY, letY, letX, letYi, letXi, letYi, letYi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 8) (maxTot := 15) (segs := segs_x3q_24) rfl
  have h2 : evalPair ([letXi, letXi, letXi, letY, letX, letX, letYi], [letXi, letY, letY, letX, letYi, letXi, letYi, letYi]) = applyAut (autInvertX) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letY, letXi, letYi, letX, letYi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_25 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi, .invFirst, .conjFirstGen letYi, .conjFirstGen letXi, .mulSecondByFirst, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letXi, .invFirst, .conjFirstGen letX, .conjFirstGen letY, .invSecond],
   ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY]))
]

private lemma x3q_step_25 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letY, letXi, letYi, letX, letYi, letYi])) (applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letY, letY, letXi, letYi, letX, letYi, letYi])) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 15) (maxTot := 22) (segs := segs_x3q_25) rfl
  have h2 : evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY]) = applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY])) := by
    close_eval_pair
  rwa [h2] at h1


private lemma x3q_step_26 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY])) (applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY]))) := by
  have h2 : evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY]) = applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY])) := by
    close_eval_pair
  rw [h2]; exact ACEquiv.refl _

private def segs_x3q_27 : List (List AtomicMove × WordPair) := [
  ([.conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letXi, .conjFirstGen letY, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letYi],
   ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letY, letXi, letYi, letYi, letXi, letY]))
]

private lemma x3q_step_27 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY])) (applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letY, letXi, letYi, letYi, letXi, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letY, letXi, letYi, letYi, letXi, letY, letY])) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letY, letXi, letYi, letYi, letXi, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 14) (maxTot := 21) (segs := segs_x3q_27) rfl
  have h2 : evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letY, letXi, letYi, letYi, letXi, letY]) = applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letY, letXi, letYi, letYi, letXi, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_28 : List (List AtomicMove × WordPair) := [
  ([.invFirst, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letY, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi],
   ([letXi, letXi, letXi, letY, letX, letX, letYi], [letXi, letXi, letXi, letY, letXi, letYi, letYi, letXi, letY, letX, letX, letX, letY, letX, letX, letX]))
]

private lemma x3q_step_28 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letY, letXi, letYi, letYi, letXi, letY])) (applyAut ((autTransvectionY * (autTransvectionY * (autTransvectionY * autInvertX)))) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letX, letYi, letXi, letXi, letXi, letYi, letX, letY, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letY, letXi, letYi, letYi, letXi, letY])) (evalPair ([letXi, letXi, letXi, letY, letX, letX, letYi], [letXi, letXi, letXi, letY, letXi, letYi, letYi, letXi, letY, letX, letX, letX, letY, letX, letX, letX])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 16) (maxTot := 23) (segs := segs_x3q_28) rfl
  have h2 : evalPair ([letXi, letXi, letXi, letY, letX, letX, letYi], [letXi, letXi, letXi, letY, letXi, letYi, letYi, letXi, letY, letX, letX, letX, letY, letX, letX, letX]) = applyAut ((autTransvectionY * (autTransvectionY * (autTransvectionY * autInvertX)))) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letX, letYi, letXi, letXi, letXi, letYi, letX, letY, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_29 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letXi, .conjSecondGen letYi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .mulSecondByFirst, .conjSecondGen letXi, .conjSecondGen letY, .conjSecondGen letX, .conjSecondGen letX, .conjSecondGen letX, .conjFirstGen letX, .conjFirstGen letY, .conjSecondGen letY, .conjSecondGen letXi, .conjSecondGen letYi, .conjSecondGen letYi],
   ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letXi, letYi, letYi, letX, letY, letY]))
]

private lemma x3q_step_29 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letX, letYi, letXi, letXi, letXi, letYi, letX, letY, letY])) (applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letXi, letYi, letYi, letX, letY, letY]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letX, letYi, letXi, letXi, letXi, letYi, letX, letY, letY])) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letXi, letYi, letYi, letX, letY, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 20) (maxTot := 27) (segs := segs_x3q_29) rfl
  have h2 : evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letXi, letYi, letYi, letX, letY, letY]) = applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letXi, letYi, letYi, letX, letY, letY])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_30 : List (List AtomicMove × WordPair) := [
  ([.invFirst, .invSecond, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letX],
   ([letY, letX, letX, letYi, letXi, letXi, letXi], [letY, letY, letX, letYi, letXi, letXi, letXi, letYi, letYi, letXi]))
]

private lemma x3q_step_30 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letXi, letYi, letYi, letX, letY, letY])) (applyAut (autSwap) (evalPair ([letX, letY, letY, letXi, letYi, letYi, letYi], [letX, letX, letY, letXi, letYi, letYi, letYi, letXi, letXi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letYi], [letX, letX, letX, letY, letXi, letYi, letYi, letX, letY, letY])) (evalPair ([letY, letX, letX, letYi, letXi, letXi, letXi], [letY, letY, letX, letYi, letXi, letXi, letXi, letYi, letYi, letXi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 10) (maxTot := 17) (segs := segs_x3q_30) rfl
  have h2 : evalPair ([letY, letX, letX, letYi, letXi, letXi, letXi], [letY, letY, letX, letYi, letXi, letXi, letXi, letYi, letYi, letXi]) = applyAut (autSwap) (evalPair ([letX, letY, letY, letXi, letYi, letYi, letYi], [letX, letX, letY, letXi, letYi, letYi, letYi, letXi, letXi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_31 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen letXi, .conjSecondGen letXi, .invFirst, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letYi, .conjFirstGen letXi, .conjFirstGen letY, .mulSecondByFirst, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letY, .invSecond, .mulFirstBySecond, .invSecond, .invFirst, .invSecond, .mulSecondByFirst, .invSecond, .mulFirstBySecond, .invFirst, .conjFirstGen letXi, .conjFirstGen letYi, .conjFirstGen letX, .conjFirstGen letX, .conjFirstGen letYi, .invSecond, .conjSecondGen letYi, .conjSecondGen letX, .conjSecondGen letY, .conjSecondGen letY, .conjSecondGen letY],
   ([letX, letX, letX, letY, letXi, letXi, letY], [letX, letY, letY, letXi, letYi, letYi, letYi]))
]

private lemma x3q_step_31 :
    ACEquiv (evalPair ([letX, letY, letY, letXi, letYi, letYi, letYi], [letX, letX, letY, letXi, letYi, letYi, letYi, letXi, letXi, letYi])) (applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letY], [letX, letY, letY, letXi, letYi, letYi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letY, letY, letXi, letYi, letYi, letYi], [letX, letX, letY, letXi, letYi, letYi, letYi, letXi, letXi, letYi])) (evalPair ([letX, letX, letX, letY, letXi, letXi, letY], [letX, letY, letY, letXi, letYi, letYi, letYi])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 17) (maxTot := 24) (segs := segs_x3q_31) rfl
  have h2 : evalPair ([letX, letX, letX, letY, letXi, letXi, letY], [letX, letY, letY, letXi, letYi, letYi, letYi]) = applyAut (1) (evalPair ([letX, letX, letX, letY, letXi, letXi, letY], [letX, letY, letY, letXi, letYi, letYi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1

private def segs_x3q_32 : List (List AtomicMove × WordPair) := [
  ([.invSecond, .conjSecondGen letYi, .conjSecondGen letYi, .conjSecondGen letYi],
   ([letX, letX, letX, letY, letXi, letXi, letY], [letX, letYi, letYi, letXi, letY, letY, letY]))
]

private lemma x3q_step_32 :
    ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letY], [letX, letY, letY, letXi, letYi, letYi, letYi])) (applyAut ((autInvertX * autInvertY)) (evalPair ([letXi, letXi, letXi, letYi, letX, letX, letYi], [letXi, letY, letY, letX, letYi, letYi, letYi]))) := by
  have h1 : ACEquiv (evalPair ([letX, letX, letX, letY, letXi, letXi, letY], [letX, letY, letY, letXi, letYi, letYi, letYi])) (evalPair ([letX, letX, letX, letY, letXi, letXi, letY], [letX, letYi, letYi, letXi, letY, letY, letY])) :=
    acEquiv_of_checkAtomicSegments (maxRel := 7) (maxTot := 14) (segs := segs_x3q_32) rfl
  have h2 : evalPair ([letX, letX, letX, letY, letXi, letXi, letY], [letX, letYi, letYi, letXi, letY, letY, letY]) = applyAut ((autInvertX * autInvertY)) (evalPair ([letXi, letXi, letXi, letYi, letX, letX, letYi], [letXi, letY, letY, letX, letYi, letYi, letYi])) := by
    close_eval_pair
  rwa [h2] at h1


/-- Literal `ACEquiv` collapse of the non-Miller–Schupp `X3` block (`AABBaab, ABABabb`) and all
its `Aut(F₂)` images into `millerSchuppP2 2` (class `14_1`). -/
theorem collapse_X3_nonMS_block_autF2 (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ length14CensusX3Block2) (millerSchuppP2 2) := by
  have hEndP2 : ACEquiv (evalPair ([letXi, letXi, letXi, letYi, letX, letX, letYi], [letXi, letY, letY, letX, letYi, letYi, letYi])) (millerSchuppP2 2) := by
    have hEq : evalPair ([letXi, letXi, letXi, letYi, letX, letX, letYi], [letXi, letY, letY, letX, letYi, letYi, letYi]) =
        ![genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹),
          baumslagSolitarRelator 2] := by
      funext i; fin_cases i
      · dsimp only [evalPair]
        simp only [Fin.zero_eta, Matrix.cons_val_zero,
          evalWord_cons_letX, evalWord_cons_letXi, evalWord_cons_letY, evalWord_cons_letYi,
          evalWord_nil, fg_pow_two, mul_one, mul_assoc]
      · dsimp only [evalPair, baumslagSolitarRelator]
        have h23 : (2 : ℤ) + 1 = 3 := rfl
        rw [h23]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, zpow_ofNat,
          evalWord_cons_letX, evalWord_cons_letXi, evalWord_cons_letY, evalWord_cons_letYi,
          evalWord_nil, fg_pow_two, fg_pow_three, mul_inv_rev, mul_one, mul_assoc]
    rw [hEq]
    exact acEquiv_swap_pair
      (genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹))
      (baumslagSolitarRelator 2)
  have hChain : ACEquiv (evalPair ([letX, letX, letY, letY, letXi, letXi, letYi], [letX, letY, letX, letY, letXi, letYi, letYi])) (millerSchuppP2 2) :=
    (acEquiv_quotient_step ((autInvertX * autInvertY)) (acEquiv_autF2_millerSchuppP2 2) x3q_step_0 (acEquiv_quotient_step ((autTransvectionX * (autInvertY * autInvertX))) (acEquiv_autF2_millerSchuppP2 2) x3q_step_1 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_2 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_3 (acEquiv_quotient_step (autSwap) (acEquiv_autF2_millerSchuppP2 2) x3q_step_4 (acEquiv_quotient_step ((autTransvectionY⁻¹ * (autTransvectionY⁻¹ * (autTransvectionY⁻¹ * autInvertX)))) (acEquiv_autF2_millerSchuppP2 2) x3q_step_5 (acEquiv_quotient_step ((autTransvectionX⁻¹ * (autInvertY * autTransvectionY⁻¹))) (acEquiv_autF2_millerSchuppP2 2) x3q_step_6 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_7 (acEquiv_quotient_step ((autTransvectionY⁻¹ * autTransvectionY⁻¹)) (acEquiv_autF2_millerSchuppP2 2) x3q_step_8 (acEquiv_quotient_step ((autTransvectionY * (autInvertX * autSwap))) (acEquiv_autF2_millerSchuppP2 2) x3q_step_9 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_10 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_11 (acEquiv_quotient_step ((autInvertY * (autTransvectionY⁻¹ * (autTransvectionY⁻¹ * autTransvectionY⁻¹)))) (acEquiv_autF2_millerSchuppP2 2) x3q_step_12 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_13 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_14 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_15 (acEquiv_quotient_step ((autTransvectionY⁻¹ * autInvertX)) (acEquiv_autF2_millerSchuppP2 2) x3q_step_16 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_17 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_18 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_19 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_20 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_21 (acEquiv_quotient_step ((autTransvectionY * (autInvertX * autSwap))) (acEquiv_autF2_millerSchuppP2 2) x3q_step_22 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_23 (acEquiv_quotient_step (autInvertX) (acEquiv_autF2_millerSchuppP2 2) x3q_step_24 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_25 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_26 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_27 (acEquiv_quotient_step ((autTransvectionY * (autTransvectionY * (autTransvectionY * autInvertX)))) (acEquiv_autF2_millerSchuppP2 2) x3q_step_28 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_29 (acEquiv_quotient_step (autSwap) (acEquiv_autF2_millerSchuppP2 2) x3q_step_30 (acEquiv_quotient_step (1) (acEquiv_autF2_millerSchuppP2 2) x3q_step_31 (acEquiv_quotient_step ((autInvertX * autInvertY)) (acEquiv_autF2_millerSchuppP2 2) x3q_step_32 hEndP2)))))))))))))))))))))))))))))))))
  have hStart : evalPair ([letX, letX, letY, letY, letXi, letXi, letYi], [letX, letY, letX, letY, letXi, letYi, letYi]) = length14CensusX3Block2 := by
    close_eval_pair
  rw [hStart] at hChain
  exact (acEquiv_applyAut φ hChain).trans (acEquiv_autF2_millerSchuppP2 2 φ)

end TruthMines.AndrewsCurtisConjecture
