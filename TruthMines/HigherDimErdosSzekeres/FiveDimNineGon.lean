import TruthMines.HigherDimErdosSzekeres.CertEngine

/-!
# Twelve-Point General-Position Witness in `ℝ^5` with No Convex Nine-Polytope

This module constructs an explicit twelve-point integer configuration in `ℝ^5` in strict general
position (all `C(12, 6) = 924` simplices have strictly nonzero determinant) together with a
`41`-element exact barycentric containment cover refuting every `C(12, 9) = 220`
nine-element subset, proving `g^(5)(9) ≥ 13` and `h^(5)(9) ≥ 13`.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimErdosSzekeres

/-- Exact integer coordinates of the twelve-point witness in `ℝ^5`. -/
def fiveDimCoords : ℕ → ℕ → ℤ
  | 0, _ => 0
  | 1, 0 => 192 | 1, 1 => 660 | 1, 2 => 504 | 1, 3 => 113 | 1, 4 => 225
  | 2, 0 => 2000
  | 2, _ => 0
  | 3, 0 => 276 | 3, 1 => 236 | 3, 2 => 187 | 3, 3 => 42 | 3, 4 => 1028
  | 4, 1 => 2000
  | 4, _ => 0
  | 5, 0 => 36 | 5, 1 => 260 | 5, 2 => 301 | 5, 3 => 65 | 5, 4 => 575
  | 6, 0 => 118 | 6, 1 => 868 | 6, 2 => 467 | 6, 3 => 114 | 6, 4 => 260
  | 7, 0 => 108 | 7, 1 => 839 | 7, 2 => 546 | 7, 3 => 46 | 7, 4 => 326
  | 8, 2 => 2000
  | 8, _ => 0
  | 9, 3 => 2000
  | 9, _ => 0
  | 10, 0 => 51 | 10, 1 => 331 | 10, 2 => 1144 | 10, 3 => 277 | 10, 4 => 128
  | 11, 4 => 2000
  | 11, _ => 0
  | _, _ => 0

/-- The twelve-point witness configuration in `ℝ^5`. -/
noncomputable def fiveDimWitness : Finset (Fin 5 → ℝ) :=
  intPointFinset 12 5 fiveDimCoords

/-- Exact positive-integer barycentric cover of all nine-element subsets of `fiveDimWitness`. -/
def fiveDimCerts : List BaryCert := [
  ⟨1, [(0, 3292570125), (2, 1733290392), (3, 3968492000), (4, 5910029483), (7, 2793342000), (10, 10394344000)]⟩,
  ⟨3, [(0, 342481), (1, 5714000), (2, 2828907), (5, 4258000), (6, 1341000), (11, 11118612)]⟩,
  ⟨1, [(0, 171), (2, 4092), (4, 12840), (5, 18000), (8, 8883), (9, 2014)]⟩,
  ⟨6, [(0, 15072), (1, 1166000), (4, 382558), (7, 2516000), (9, 115653), (11, 4717)]⟩,
  ⟨3, [(0, 161949), (2, 206076), (7, 472000), (8, 28037), (9, 24382), (11, 785556)]⟩,
  ⟨5, [(0, 18009077), (3, 4438000), (4, 4103960), (8, 776273), (10, 10952000), (11, 11260690)]⟩,
  ⟨10, [(1, 5258000), (2, 640032), (6, 111492000), (8, 145875234), (9, 35293435), (11, 4297299)]⟩,
  ⟨7, [(1, 87604290500), (3, 209615636500), (4, 241244271477), (5, 18438628500), (6, 191190750000), (8, 158371595023)]⟩,
  ⟨6, [(2, 22103379336), (3, 87331861000), (4, 246740061151), (5, 114641760000), (9, 928553513), (10, 250320494000)]⟩,
  ⟨5, [(0, 19790297762), (1, 696226000), (7, 13501448000), (9, 367359639), (10, 7785568000), (11, 13106204599)]⟩,
  ⟨7, [(2, 4805930), (4, 38762659), (5, 14864000), (6, 52646000), (8, 26822529), (11, 13572882)]⟩,
  ⟨10, [(0, 501635), (2, 270412), (6, 514000), (7, 25044000), (8, 30124585), (9, 8373368)]⟩,
  ⟨10, [(1, 1614000), (3, 524000), (4, 880484), (8, 4641942), (9, 1132117), (11, 119457)]⟩,
  ⟨3, [(0, 2251715847), (2, 2966174841), (6, 5127843000), (7, 980432000), (10, 1416088000), (11, 11589421312)]⟩,
  ⟨5, [(0, 18808310), (3, 142000), (6, 15816000), (8, 4259652), (9, 815731), (11, 13088307)]⟩,
  ⟨10, [(1, 237791808625), (3, 4833293125), (5, 2125642125), (7, 1063569477500), (8, 1465129165162), (9, 401688708463)]⟩,
  ⟨6, [(1, 8044549631000), (4, 2658500619663), (5, 267710115000), (7, 16581190836000), (9, 765189381337), (10, 52792758000)]⟩,
  ⟨3, [(2, 92233872), (4, 1125358), (5, 201762000), (7, 146300000), (9, 5868281), (11, 304636489)]⟩,
  ⟨1, [(0, 205075412), (2, 149413579), (5, 143397000), (6, 2074135000), (8, 56494009), (10, 312500000)]⟩,
  ⟨10, [(0, 4284), (3, 461000), (4, 140135), (6, 4275000), (8, 6043476), (9, 1462105)]⟩,
  ⟨7, [(0, 1179), (1, 92000), (2, 3372), (4, 64447), (8, 38514), (11, 26488)]⟩,
  ⟨5, [(0, 2657515039663), (1, 19815047000), (6, 1102078917000), (7, 691106266000), (10, 1172268530000), (11, 1809298783337)]⟩,
  ⟨6, [(0, 165689), (2, 111175), (4, 838415), (9, 1057), (10, 934000), (11, 237664)]⟩,
  ⟨3, [(1, 406344500), (2, 307445289), (4, 79132414), (5, 618628500), (10, 84326000), (11, 1110934797)]⟩,
  ⟨1, [(0, 17575428), (2, 9900651), (3, 5925000), (6, 156345000), (8, 15288927), (9, 2700994)]⟩,
  ⟨3, [(0, 17768919), (1, 102940000), (2, 30199200), (8, 48611), (10, 2104000), (11, 137773270)]⟩,
  ⟨3, [(1, 112695908750), (2, 76811121727), (5, 147636787750), (6, 53281762000), (7, 1027443000), (11, 285985361023)]⟩,
  ⟨7, [(1, 192232000), (3, 122786000), (4, 198321279), (6, 51384000), (8, 122365883), (11, 24584838)]⟩,
  ⟨10, [(2, 57867), (3, 501635000), (6, 6231999000), (7, 1045204000), (8, 9280503245), (9, 2290108888)]⟩,
  ⟨10, [(2, 2276247), (4, 6629992), (5, 10428000), (7, 115978000), (8, 162521864), (9, 44391897)]⟩,
  ⟨5, [(0, 11290), (1, 6000), (4, 2180), (8, 3304), (9, 701), (11, 8525)]⟩,
  ⟨7, [(0, 339061), (2, 69593), (3, 6301000), (4, 6756592), (6, 8399000), (8, 4702754)]⟩,
  ⟨6, [(1, 3320232000), (3, 425081000), (4, 1659240947), (9, 18912673), (10, 1310134000), (11, 229312380)]⟩,
  ⟨1, [(0, 34712220871), (2, 19527062969), (3, 6199901320), (6, 236401179320), (7, 43943765120), (10, 56567458240)]⟩,
  ⟨6, [(0, 519975), (1, 20564000), (2, 113208), (4, 7411317), (7, 51930000), (9, 2369500)]⟩,
  ⟨1, [(0, 584229), (2, 441168), (5, 474000), (6, 6420000), (8, 604353), (9, 106250)]⟩,
  ⟨10, [(0, 17005137), (1, 4479160000), (3, 110938000), (7, 20265680000), (8, 27864934993), (9, 7640929870)]⟩,
  ⟨5, [(0, 6288757059), (3, 981712000), (4, 885372117), (7, 1552546000), (10, 3673640000), (11, 4006392824)]⟩,
  ⟨5, [(0, 19105621), (4, 28098), (6, 13314000), (8, 900149), (10, 7132000), (11, 13264132)]⟩,
  ⟨3, [(1, 117468500), (2, 72749527), (4, 1027443), (5, 138602500), (6, 42163000), (11, 272981530)]⟩,
  ⟨10, [(3, 1647203000), (4, 476801441), (5, 34272000), (6, 15734421000), (8, 22103379336), (9, 5347521223)]⟩
]

private theorem fiveDimCoords_distinct : distinctPoints 12 5 fiveDimCoords = true := by
  decide

private theorem fiveDimCoords_simplices_nondeg :
    allSimplicesFiveNondeg 12 fiveDimCoords = true := by
  decide

private theorem fiveDimCoords_no_polytope_cert :
    noConvexPolytopeCert 12 5 9 fiveDimCoords fiveDimCerts = true := by
  decide

/-- The five-dimensional witness has cardinality twelve. -/
theorem fiveDimWitness_card : fiveDimWitness.card = 12 :=
  intPointFinset_card_of_distinctPoints fiveDimCoords_distinct

/-- Every six-element subset of `fiveDimWitness` is affinely independent over `ℝ`. -/
theorem fiveDimWitness_generalPosition : InGeneralPosition 5 fiveDimWitness :=
  inGeneralPosition_five_of_cert fiveDimCoords_distinct fiveDimCoords_simplices_nondeg

/-- `fiveDimWitness` contains no nine-element subset in convex position. -/
theorem fiveDimWitness_no_nine_gon : ¬ HasConvexPolytope 5 9 fiveDimWitness :=
  not_hasConvexPolytope_of_cert fiveDimCoords_distinct fiveDimCoords_no_polytope_cert

/-- `fiveDimWitness` contains no nine-element convex hole. -/
theorem fiveDimWitness_no_nine_hole : ¬ HasConvexHole 5 9 fiveDimWitness :=
  not_hasConvexHole_of_not_hasConvexPolytope fiveDimWitness_no_nine_gon

/-- There exists a twelve-point finite subset of `ℝ^5` in strict general position containing no
nine-element subset in convex position. -/
theorem exists_twelve_points_five_dim_no_nine_gon :
    ∃ pts : Finset (Fin 5 → ℝ),
      pts.card = 12 ∧ InGeneralPosition 5 pts ∧ ¬ HasConvexPolytope 5 9 pts :=
  ⟨fiveDimWitness, fiveDimWitness_card, fiveDimWitness_generalPosition, fiveDimWitness_no_nine_gon⟩

/-- There exists a twelve-point finite subset of `ℝ^5` in strict general position containing no
nine-element convex hole. -/
theorem exists_twelve_points_five_dim_no_nine_hole :
    ∃ pts : Finset (Fin 5 → ℝ),
      pts.card = 12 ∧ InGeneralPosition 5 pts ∧ ¬ HasConvexHole 5 9 pts :=
  ⟨fiveDimWitness, fiveDimWitness_card, fiveDimWitness_generalPosition, fiveDimWitness_no_nine_hole⟩

/-- Exact lower bound `g^(5)(9) ≥ 13`. -/
theorem erdosSzekeresThreshold_five_nine_ge :
    ((13 : ℕ) : ENat) ≤ erdosSzekeresThreshold 5 9 :=
  erdosSzekeresThreshold_ge_of_witness exists_twelve_points_five_dim_no_nine_gon

/-- Exact lower bound `h^(5)(9) ≥ 13`. -/
theorem convexHoleThreshold_five_nine_ge :
    ((13 : ℕ) : ENat) ≤ convexHoleThreshold 5 9 :=
  convexHoleThreshold_ge_of_no_polytope_witness exists_twelve_points_five_dim_no_nine_gon

end TruthMines.HigherDimErdosSzekeres
