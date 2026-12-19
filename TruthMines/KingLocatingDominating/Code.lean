import TruthMines.KingLocatingDominating.Density

/-!
# A radius-2 locating-dominating code of the king grid with density 3/25

Salo and Törmä (*Finding codes on infinite grids automatically*, Fundamenta Informaticae, 2024;
arXiv:2303.00557) list the minimum density of a radius-2 locating-dominating code of the king
grid among the open problems of the area, with known bounds `[1/10, 1/8]`.

The code below has period lattice `⟨(10, 0), (5, 5)⟩` and six codewords per fundamental
domain `[0, 10) × [0, 5)`, namely `(0, 4), (2, 1), (4, 0), (6, 3), (7, 2), (8, 0)`. Its
density is `6/50 = 3/25 < 1/8`.
-/

set_option autoImplicit false

namespace TruthMines.KingLocatingDominating

/-- Pattern of the code on the fundamental domain `[0, 10) × [0, 5)`; cell `(i, j)` has
index `5 i + j`. -/
def pattern : List Bool :=
  [false, false, false, false, true, false, false, false, false, false,
   false, true, false, false, false, false, false, false, false, false,
   true, false, false, false, false, false, false, false, false, false,
   false, false, false, true, false, false, false, true, false, false,
   true, false, false, false, false, false, false, false, false, false]

/-- The periodic code with lattice `⟨(10, 0), (5, 5)⟩`. -/
def code : Set (ℤ × ℤ) := periodicCode 10 5 5 pattern

theorem code_checkDom : checkDom 10 5 5 pattern 2 = true := by decide +kernel

theorem code_checkSep : checkSep 10 5 5 pattern 2 = true := by decide +kernel

theorem code_count : ∑ j ∈ Finset.range (10 * 5), ∑ i ∈ Finset.range 10,
    (if inCode 10 5 5 pattern ((i : ℤ), (j : ℤ)) = true then (1 : ℤ) else 0) = 60 := by
  decide +kernel

theorem code_spec : IsLocatingDominating 2 code ∧ upperDensity code = 3 / 25 := by
  have h := periodicCode_spec 10 5 5 pattern 2 (by norm_num) (by norm_num)
    code_checkDom code_checkSep 60 code_count
  simp only [Nat.cast_ofNat] at h
  refine ⟨h.1, ?_⟩
  rw [code, h.2]
  norm_num

/-- The king grid has a radius-2 locating-dominating code of upper density `3/25`, below the
previously best known density `1/8`. -/
theorem exists_locatingDominating_density_three_div_twentyfive :
    ∃ C : Set (ℤ × ℤ), IsLocatingDominating 2 C ∧ upperDensity C = 3 / 25 :=
  ⟨code, code_spec⟩

end TruthMines.KingLocatingDominating
