module

public import TruthMines.Results.HigherDimErdosSzekeres.Spatial7Gon

/-!
# Thirteen points in three dimensions with no convex 7-hole

The four supporting indices of a barycentric certificate suffice to exclude a hole.
The fifth point either spoils convex position or violates emptiness. The 63 certificates
below cover all 1716 seven-element subsets of an integer configuration.

This file proves the lower bound only. The matching upper bound appears in Theorem 2
of M. Scheucher, Computing in Geometry and Topology 2 (2023), doi:10.57717/cgt.v2i1.12.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HigherDimErdosSzekeres

/-- To rule out a hole, require only the support of a valid barycentric identity
to belong to the selected set. -/
theorem not_hasConvexHole_of_pruned_cover {count dim size : ℕ} {coords : ℕ → ℕ → ℤ}
    {certs : List BaryCert}
    (hDist : distinctPoints count dim coords = true)
    (hValid : certs.all (certValid count dim coords) = true)
    (hCover : allSubsetsCoveredPruned count size 0
      (certs.map fun cert => termsMask cert.terms) = true) :
    ¬ HasConvexHole dim size (intPointFinset count dim coords) := by
  rintro ⟨sub, hCard, hSub, hConv, hEmpty⟩
  obtain ⟨cert, hMem, hBits⟩ := exists_cert_of_pruned_cover
    (fun c => termsMask c.terms) hDist hCover hSub hCard
  have hCert := List.all_eq_true.mp hValid cert hMem
  have hLt : cert.interior < count := by
    simp only [certValid, Bool.and_eq_true, decide_eq_true_eq] at hCert
    exact hCert.1.1.1
  let i : Fin count := ⟨cert.interior, hLt⟩
  have hHull := mem_convexHull_erase_of_cert (sub := sub) hDist hCert hLt
    (fun _ hPair hBound => hBits hBound (testBit_termsMask_of_mem hPair))
  by_cases hIn : intPointReal dim coords i ∈ sub
  · exact hConv _ hIn hHull
  · have hPt : intPointReal dim coords i ∈ intPointFinset count dim coords :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    apply hEmpty _ hPt hIn
    rw [Finset.erase_eq_of_notMem hIn] at hHull
    exact hHull

/-- Integer coordinates, indexed from zero. -/
def spatial7HoleCoords : ℕ → ℕ → ℤ
  | 0, 0 => 100000 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 100000 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 100000
  | 3, 0 => 16252 | 3, 1 => 23415 | 3, 2 => 31428
  | 4, 0 => 15836 | 4, 1 => 25020 | 4, 2 => 29429
  | 5, 0 => 16870 | 5, 1 => 24427 | 5, 2 => 29142
  | 6, 0 => 16936 | 6, 1 => 24244 | 6, 2 => 29123
  | 7, 0 => 16917 | 7, 1 => 24526 | 7, 2 => 28918
  | 8, 0 => 17782 | 8, 1 => 23716 | 8, 2 => 28972
  | 9, 0 => 17084 | 9, 1 => 23767 | 9, 2 => 29279
  | 10, 0 => 17212 | 10, 1 => 23935 | 10, 2 => 28735
  | 11, 0 => 15845 | 11, 1 => 24323 | 11, 2 => 28768
  | 12, 0 => 0 | 12, 1 => 0 | 12, 2 => 0
  | _, _ => 0

noncomputable def spatial7HoleWitness : Finset (Fin 3 → ℝ) :=
  intPointFinset 13 3 spatial7HoleCoords

/-- Each row gives the contained point and four (support index, weight) pairs. -/
def spatial7HoleCerts : List BaryCert := [
  ⟨5, [(0, 343294), (1, 8731735), (2, 4524971), (6, 2956100000)]⟩,
  ⟨6, [(3, 23314476), (4, 3990021), (5, 357433126), (10, 159154750)]⟩,
  ⟨10, [(7, 1633784490), (8, 1617647477), (9, 69102609), (12, 25055049)]⟩,
  ⟨6, [(0, 583280575), (3, 21145408403), (7, 104088096525), (11, 29338665903)]⟩,
  ⟨6, [(1, 7115144), (4, 23342622307), (8, 35961912250), (11, 4240505176)]⟩,
  ⟨3, [(2, 1697594932), (5, 27168267749), (9, 16460665450), (11, 7115356974)]⟩,
  ⟨11, [(4, 5832104319), (6, 1639656491), (10, 510775500), (12, 153651398)]⟩,
  ⟨4, [(1, 2446982053), (3, 69949036000), (5, 38827400000), (12, 1925733947)]⟩,
  ⟨9, [(2, 25055049), (7, 86384490), (8, 52547477), (10, 3170222875)]⟩,
  ⟨8, [(0, 12116892), (5, 196665365), (6, 188443895), (9, 941897247)]⟩,
  ⟨3, [(0, 477668), (2, 1296647), (4, 31220000), (12, 365685)]⟩,
  ⟨5, [(1, 33957352), (3, 472400136), (9, 2397016681), (10, 1028778487)]⟩,
  ⟨5, [(2, 5954596), (3, 9852863), (6, 214260894), (7, 1965997550)]⟩,
  ⟨10, [(0, 108893937), (6, 2240943066), (8, 8202595681), (11, 9562611930)]⟩,
  ⟨6, [(4, 2080257), (5, 27930586), (7, 29854504), (9, 31749574)]⟩,
  ⟨7, [(1, 25936087), (5, 5332497239), (10, 2411839540), (11, 20619879)]⟩,
  ⟨9, [(3, 7916415365), (6, 20867269865), (8, 20181619356), (12, 258250807)]⟩,
  ⟨5, [(0, 43043760), (4, 7723047993), (8, 4679098483), (10, 409549823)]⟩,
  ⟨3, [(1, 3440144), (2, 15268411), (9, 406300000), (12, 2091445)]⟩,
  ⟨3, [(2, 1254946175), (6, 28431498213), (10, 2979403475), (11, 4697756456)]⟩,
  ⟨5, [(0, 2704238459), (1, 675011541), (4, 247751050000), (9, 199806950000)]⟩,
  ⟨10, [(0, 2563802007), (5, 598278000000), (8, 219803750000), (12, 7723047993)]⟩,
  ⟨5, [(1, 12345019), (3, 4129555932), (7, 39797018486), (8, 975730447)]⟩,
  ⟨9, [(0, 13040459), (2, 220784541), (3, 2737675000), (10, 38815359375)]⟩,
  ⟨3, [(2, 133103201), (4, 1292173973), (8, 288609030), (9, 2715343485)]⟩,
  ⟨10, [(0, 6572052787), (6, 1260228000000), (7, 40766500000), (12, 10704047213)]⟩,
  ⟨4, [(1, 70151935933), (2, 75743364067), (7, 2109532900000), (11, 3332545100000)]⟩,
  ⟨6, [(3, 62274573), (5, 1695650525), (8, 530252450), (11, 269555298)]⟩,
  ⟨6, [(5, 4444557680), (9, 1236903663), (10, 541426601), (12, 2311920)]⟩,
  ⟨4, [(1, 102263662), (3, 2876952980), (6, 351611069), (11, 3984748428)]⟩,
  ⟨11, [(2, 4749164067), (4, 2285772100000), (7, 1126287200000), (12, 70151935933)]⟩,
  ⟨7, [(1, 33841013), (6, 5991773624), (8, 58950929), (10, 1381871744)]⟩,
  ⟨11, [(4, 138655521), (5, 20431020), (6, 39079969), (12, 3933742)]⟩,
  ⟨6, [(3, 6289440), (7, 44815840), (9, 5314627), (10, 15822149)]⟩,
  ⟨7, [(0, 291248444), (4, 18434980673), (10, 1785864067), (11, 4474263307)]⟩,
  ⟨9, [(3, 30391537190), (8, 117040267749), (11, 41734539730), (12, 275067503)]⟩,
  ⟨7, [(0, 5973517487), (1, 48933982513), (9, 4565400000000), (11, 401962100000)]⟩,
  ⟨5, [(0, 6366190), (3, 18542126), (4, 554679951), (6, 845101947)]⟩,
  ⟨5, [(2, 31749574), (4, 9852863), (6, 1179941967), (7, 9955893700)]⟩,
  ⟨8, [(0, 74924979), (5, 1622317000), (7, 376887790), (9, 6238711864)]⟩,
  ⟨6, [(4, 108893937), (8, 153651398), (10, 14230288), (11, 12954456)]⟩,
  ⟨3, [(1, 3506840), (2, 18484379), (10, 406300000), (12, 2008781)]⟩,
  ⟨7, [(0, 236669971), (4, 13867123220), (5, 1785864067), (11, 4280741967)]⟩,
  ⟨5, [(1, 4176552753), (2, 2127347247), (6, 1374130100000), (8, 17164700000)]⟩,
  ⟨7, [(1, 105179153), (4, 144339153), (5, 21393436693), (10, 9968941967)]⟩,
  ⟨11, [(3, 4749164067), (4, 87537451406), (7, 38086976725), (12, 2649057227)]⟩,
  ⟨8, [(0, 102072773), (3, 1593768655), (6, 3020269779), (10, 5962464869)]⟩,
  ⟨3, [(2, 3714723861), (6, 97146884000), (11, 10171808000), (12, 119176139)]⟩,
  ⟨6, [(5, 68124374), (7, 41559359), (9, 51049979), (11, 2080257)]⟩,
  ⟨5, [(0, 454600177), (1, 409549823), (4, 206098400000), (8, 199806950000)]⟩,
  ⟨7, [(1, 2096480), (6, 254806728), (9, 58950929), (10, 70440743)]⟩,
  ⟨10, [(1, 6079621533), (8, 1992437050000), (11, 614985300000), (12, 11059828467)]⟩,
  ⟨3, [(2, 2041888321), (7, 28431498213), (10, 18062248594), (11, 7523184199)]⟩,
  ⟨8, [(0, 2665782), (1, 655741), (2, 78477), (9, 295300000)]⟩,
  ⟨5, [(0, 35710149), (2, 197489851), (3, 17020550000), (7, 231527000000)]⟩,
  ⟨5, [(1, 448589229), (3, 2704238459), (4, 1028778487), (9, 48143348675)]⟩,
  ⟨11, [(1, 6799044157), (4, 2754675700000), (9, 1073245700000), (12, 75558755843)]⟩,
  ⟨9, [(2, 13132752), (6, 69107592), (8, 29711536), (10, 1670696927)]⟩,
  ⟨9, [(0, 209836281), (2, 1071623719), (8, 117700780000), (11, 65574100000)]⟩,
  ⟨11, [(2, 1639656491), (4, 3939740100000), (10, 1126287200000), (12, 93291043509)]⟩,
  ⟨6, [(3, 27930586), (4, 15822149), (7, 582268396), (9, 321432326)]⟩,
  ⟨6, [(3, 1668249), (5, 5314627), (7, 7980042), (10, 5954596)]⟩,
  ⟨10, [(5, 552820872), (7, 5127604014), (8, 5603560847), (12, 86702403)]⟩
]

private theorem spatial7Hole_distinct : distinctPoints 13 3 spatial7HoleCoords = true := by
  decide

private theorem spatial7Hole_simplices_nondeg :
    allSimplices3Nondeg 13 spatial7HoleCoords = true := by
  decide

private theorem spatial7Hole_valid :
    spatial7HoleCerts.all (certValid 13 3 spatial7HoleCoords) = true := by
  decide

private theorem spatial7Hole_cover :
    allSubsetsCoveredPruned 13 7 0 (spatial7HoleCerts.map fun c => termsMask c.terms) = true := by
  decide

theorem spatial7HoleWitness_card : spatial7HoleWitness.card = 13 :=
  intPointFinset_card_of_distinctPoints spatial7Hole_distinct

theorem spatial7HoleWitness_inGeneralPosition : InGeneralPosition 3 spatial7HoleWitness :=
  inGeneralPosition_3_of_cert spatial7Hole_distinct spatial7Hole_simplices_nondeg

theorem spatial7HoleWitness_no_hole : ¬ HasConvexHole 3 7 spatial7HoleWitness :=
  not_hasConvexHole_of_pruned_cover spatial7Hole_distinct spatial7Hole_valid spatial7Hole_cover

theorem exists_dim_3_no_7_hole_witness :
    ∃ pts : Finset (Fin 3 → ℝ),
      pts.card = 13 ∧ InGeneralPosition 3 pts ∧ ¬ HasConvexHole 3 7 pts :=
  ⟨spatial7HoleWitness, spatial7HoleWitness_card, spatial7HoleWitness_inGeneralPosition,
    spatial7HoleWitness_no_hole⟩

/-- The existing 12-point no-7-gon bound excludes all sizes below 13.
The new witness excludes 13 itself, without assuming that holes persist under inclusion. -/
theorem convexHoleThreshold_3_7_ge_fourteen :
    ((14 : ℕ) : ENat) ≤ convexHoleThreshold 3 7 := by
  refine le_sInf fun bound hBound => ?_
  have hLower : ((13 : ℕ) : ENat) ≤ bound :=
    convexHoleThreshold_3_7_ge.trans (sInf_le hBound)
  rcases hBound with ⟨n, rfl, hAll⟩
  have hMin : 13 ≤ n := Nat.cast_le.mp hLower
  have hNe : n ≠ 13 := by
    rintro rfl
    obtain ⟨pts, hCard, hGen, hNo⟩ := exists_dim_3_no_7_hole_witness
    exact hNo (hAll pts hCard hGen)
  exact Nat.cast_le.mpr (show 14 ≤ n by omega)

end TruthMines.Results.HigherDimErdosSzekeres
