import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# Finite Kernel-Decidable Certificates for the Cubic-Surface `27`-Line Graph

This module contains the compact finite data and kernel-verified (`by decide`, without
`native_decide`) Boolean validators for:

* the `27`-vertex intersection graph of the `27` lines on a smooth cubic surface (complement of
  the Schläfli graph, `srg(27, 10, 1, 5)`), its `5`-blade windmill neighborhoods, its triangle-sum
  identity on `K = I + J - A`, and `G_sig ^ 2 = 18 • G_sig`;
* the stepwise `d = 1..6` positive-definite `{4; 1, -2}` Gram classification (with `1, 2, 3, 6, 10,
  15` canonical classes, exact integer adjugates, pool cardinality bound `≤ 15` for `d ≤ 5`, and
  isometric induced-subgraph embeddings into `Fin 27` for all `d ≤ 6`).
-/

set_option autoImplicit false

namespace TruthMines.ConwayNinetyNineGraph

/-- Structural list indexing with a default value, unfolded directly by the Lean kernel. -/
def listGet {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGet xs n d

/-- Adjacency bitmasks of the `27`-line intersection graph `srg(27, 10, 1, 5)` on `0..26`. -/
def cubicAdjMasks : List Nat := [
  130944, 1974080, 14823104, 52710848, 88640448, 110168000, 127038, 1970237, 14819387, 52707383, 88637487, 110166047, 132120771, 119275845, 81396297, 45483089, 23988321, 117555590, 79798922, 44131474, 23128226, 68784908, 34952468, 17619236, 9647640, 4897320, 2522160
]

/-- Boolean adjacency on `0..26` for the `27`-line graph `srg(27, 10, 1, 5)`. -/
def cubicAdjNat (u v : Nat) : Bool :=
  ((listGet cubicAdjMasks u 0) >>> v) &&& 1 == 1

/-- Boolean adjacency on `Fin 27` for the `27`-line graph `srg(27, 10, 1, 5)`. -/
def cubicAdjBool (u v : Fin 27) : Bool :=
  cubicAdjNat u.1 v.1

/-- Five-blade windmill partition of `N(v)` into `5` disjoint edges for each `v ∈ 0..26`. -/
def cubicWindmills : List (List (Nat × Nat)) := [
  [(7, 12), (8, 13), (9, 14), (10, 15), (11, 16)],
  [(6, 12), (8, 17), (9, 18), (10, 19), (11, 20)],
  [(6, 13), (7, 17), (9, 21), (10, 22), (11, 23)],
  [(6, 14), (7, 18), (8, 21), (10, 24), (11, 25)],
  [(6, 15), (7, 19), (8, 22), (9, 24), (11, 26)],
  [(6, 16), (7, 20), (8, 23), (9, 25), (10, 26)],
  [(1, 12), (2, 13), (3, 14), (4, 15), (5, 16)],
  [(0, 12), (2, 17), (3, 18), (4, 19), (5, 20)],
  [(0, 13), (1, 17), (3, 21), (4, 22), (5, 23)],
  [(0, 14), (1, 18), (2, 21), (4, 24), (5, 25)],
  [(0, 15), (1, 19), (2, 22), (3, 24), (5, 26)],
  [(0, 16), (1, 20), (2, 23), (3, 25), (4, 26)],
  [(0, 7), (1, 6), (21, 26), (22, 25), (23, 24)],
  [(0, 8), (2, 6), (18, 26), (19, 25), (20, 24)],
  [(0, 9), (3, 6), (17, 26), (19, 23), (20, 22)],
  [(0, 10), (4, 6), (17, 25), (18, 23), (20, 21)],
  [(0, 11), (5, 6), (17, 24), (18, 22), (19, 21)],
  [(1, 8), (2, 7), (14, 26), (15, 25), (16, 24)],
  [(1, 9), (3, 7), (13, 26), (15, 23), (16, 22)],
  [(1, 10), (4, 7), (13, 25), (14, 23), (16, 21)],
  [(1, 11), (5, 7), (13, 24), (14, 22), (15, 21)],
  [(2, 9), (3, 8), (12, 26), (15, 20), (16, 19)],
  [(2, 10), (4, 8), (12, 25), (14, 20), (16, 18)],
  [(2, 11), (5, 8), (12, 24), (14, 19), (15, 18)],
  [(3, 10), (4, 9), (12, 23), (13, 20), (16, 17)],
  [(3, 11), (5, 9), (12, 22), (13, 19), (15, 17)],
  [(4, 11), (5, 10), (12, 21), (13, 18), (14, 17)]
]

/-- Entry of `G_sig = 3 I + J - 3 A` on `0..26`. -/
def cubicGramNat (u v : Nat) : Int :=
  if u == v then 4 else if cubicAdjNat u v then -2 else 1

/-- Entry of `K_sig = I + J - A` on `0..26`. -/
def cubicKNat (u v : Nat) : Int :=
  if u == v then 2 else if cubicAdjNat u v then 0 else 1

/-- Boolean check of all structural identities of `srg(27, 10, 1, 5)` on `0..26`:
irreflexivity, symmetry, `10`-regularity, `(λ, μ) = (1, 5)`, `5`-blade windmill validity,
constant triangle sum `2` on every column of `K_sig`, and `G_sig ^ 2 = 18 * G_sig`. -/
def checkCubicGraphProps : Bool :=
  let verts := List.range 27
  let symIrrefl := verts.all fun u =>
    !cubicAdjNat u u && verts.all fun v => cubicAdjNat u v == cubicAdjNat v u
  let srgOk := verts.all fun u =>
    let deg := (verts.filter fun w => cubicAdjNat u w).length
    deg == 10 && verts.all fun v =>
      if u == v then true
      else
        let comm := (verts.filter fun w => cubicAdjNat u w && cubicAdjNat v w).length
        if cubicAdjNat u v then comm == 1 else comm == 5
  let windmillOk := verts.all fun v =>
    let blades := listGet cubicWindmills v []
    blades.length == 5 &&
    (List.range 5).all fun a =>
      let p := listGet blades a (0, 0)
      p.1 < 27 && p.2 < 27 &&
      cubicAdjNat v p.1 && cubicAdjNat v p.2 && cubicAdjNat p.1 p.2 &&
      (List.range 5).all fun b =>
        if a == b then true
        else
          let q := listGet blades b (0, 0)
          p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2
  let triSumOk := verts.all fun i =>
    verts.all fun j =>
      if !(i < j && cubicAdjNat i j) then true
      else verts.all fun k =>
        if !(j < k && cubicAdjNat i k && cubicAdjNat j k) then true
        else verts.all fun w =>
          cubicKNat i w + cubicKNat j w + cubicKNat k w == 2
  let gramSqOk := verts.all fun u =>
    verts.all fun v =>
      let s := verts.foldl (fun acc w => acc + cubicGramNat u w * cubicGramNat w v) 0
      s == 18 * cubicGramNat u v
  symIrrefl && srgOk && windmillOk && triSumOk && gramSqOk

theorem checkCubicGraphProps_true : checkCubicGraphProps = true := by decide

/-- Data for a canonical `d`-dimensional positive-definite `{4; 1, -2}` Gram basis class. -/
structure CanonPDClass where
  dim : Nat
  edgeMask : Nat
  det : Int
  adjugate : List (List Int)
  bMapA : List Nat
  mMapA : List Int
  bMapB : List Nat
  mMapB : List Int

def dummyCanonClass : CanonPDClass :=
  { dim := 0, edgeMask := 0, det := 0, adjugate := [], bMapA := [], mMapA := [], bMapB := [], mMapB := [] }

def canonClasses (d : Nat) : List CanonPDClass :=
  match d with
  | 1 => [
      { dim := 1, edgeMask := 0, det := 4, adjugate := [[1]], bMapA := [0], mMapA := [-1, -1], bMapB := [0], mMapB := [-1, -1] }
    ]
  | 2 => [
      { dim := 2, edgeMask := 0, det := 15, adjugate := [[4, -1], [-1, 4]], bMapA := [0, 1], mMapA := [-1, -1, -1, -1], bMapB := [0, 1], mMapB := [-1, -1, -1, -1] },
      { dim := 2, edgeMask := 1, det := 12, adjugate := [[4, 2], [2, 4]], bMapA := [0, 7], mMapA := [-1, -1, -1, 12], bMapB := [0, 7], mMapB := [-1, -1, -1, 12] }
    ]
  | 3 => [
      { dim := 3, edgeMask := 0, det := 54, adjugate := [[15, -3, -3], [-3, 15, -3], [-3, -3, 15]], bMapA := [0, 1, 2], mMapA := [-1, -1, -1, -1, -1, -1, -1, -1], bMapB := [0, 1, 2], mMapB := [-1, -1, -1, -1, -1, -1, -1, -1] },
      { dim := 3, edgeMask := 1, det := 36, adjugate := [[15, 9, -6], [9, 15, -6], [-6, -6, 12]], bMapA := [0, 7, 1], mMapA := [-1, -1, -1, -1, 6, -1, -1, 12], bMapB := [0, 7, 1], mMapB := [-1, -1, -1, -1, 6, -1, -1, 12] },
      { dim := 3, edgeMask := 3, det := 36, adjugate := [[15, 6, 6], [6, 12, 0], [6, 0, 12]], bMapA := [0, 7, 8], mMapA := [-1, -1, -1, 12, -1, 13, -1, -1], bMapB := [0, 7, 8], mMapB := [-1, -1, -1, 12, -1, 13, -1, -1] }
    ]
  | 4 => [
      { dim := 4, edgeMask := 0, det := 189, adjugate := [[54, -9, -9, -9], [-9, 54, -9, -9], [-9, -9, 54, -9], [-9, -9, -9, 54]], bMapA := [0, 1, 2, 3], mMapA := [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], bMapB := [0, 1, 2, 3], mMapB := [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1] },
      { dim := 4, edgeMask := 1, det := 108, adjugate := [[54, 36, -18, -18], [36, 54, -18, -18], [-18, -18, 36, 0], [-18, -18, 0, 36]], bMapA := [0, 7, 1, 21], mMapA := [-1, -1, -1, -1, 6, -1, -1, -1, 26, -1, -1, -1, -1, -1, -1, 12], bMapB := [0, 7, 1, 21], mMapB := [-1, -1, -1, -1, 6, -1, -1, -1, 26, -1, -1, -1, -1, -1, -1, 12] },
      { dim := 4, edgeMask := 3, det := 81, adjugate := [[54, 27, 27, -27], [27, 36, 9, -18], [27, 9, 36, -18], [-27, -18, -18, 36]], bMapA := [0, 7, 8, 6], mMapA := [-1, -1, -1, -1, -1, -1, 17, -1, -1, -1, 2, 12, 1, 13, -1, -1], bMapB := [0, 7, 8, 6], mMapB := [-1, -1, -1, -1, -1, -1, 17, -1, -1, -1, 2, 12, 1, 13, -1, -1] },
      { dim := 4, edgeMask := 7, det := 108, adjugate := [[54, 18, 18, 18], [18, 36, 0, 0], [18, 0, 36, 0], [18, 0, 0, 36]], bMapA := [0, 7, 8, 9], mMapA := [-1, -1, -1, 12, -1, 13, -1, -1, -1, 14, -1, -1, -1, -1, -1, -1], bMapB := [0, 7, 8, 9], mMapB := [-1, -1, -1, 12, -1, 13, -1, -1, -1, 14, -1, -1, -1, -1, -1, -1] },
      { dim := 4, edgeMask := 13, det := 81, adjugate := [[36, 9, -9, 18], [9, 36, 18, -9], [-9, 18, 36, -18], [18, -9, -18, 36]], bMapA := [0, 7, 2, 8], mMapA := [-1, -1, -1, 12, 6, -1, -1, -1, 1, -1, -1, -1, -1, 13, 17, -1], bMapB := [0, 7, 2, 8], mMapB := [-1, -1, -1, 12, 6, -1, -1, -1, 1, -1, -1, -1, -1, 13, 17, -1] },
      { dim := 4, edgeMask := 30, det := 81, adjugate := [[36, 9, 18, 18], [9, 36, 18, 18], [18, 18, 36, 9], [18, 18, 9, 36]], bMapA := [0, 1, 8, 9], mMapA := [26, -1, -1, -1, -1, 13, 17, -1, -1, 14, 18, -1, -1, -1, -1, -1], bMapB := [0, 1, 8, 9], mMapB := [26, -1, -1, -1, -1, 13, 17, -1, -1, 14, 18, -1, -1, -1, -1, -1] }
    ]
  | 5 => [
      { dim := 5, edgeMask := 0, det := 648, adjugate := [[189, -27, -27, -27, -27], [-27, 189, -27, -27, -27], [-27, -27, 189, -27, -27], [-27, -27, -27, 189, -27], [-27, -27, -27, -27, 189]], bMapA := [0, 1, 2, 3, 26], mMapA := [-1, -1, -1, -1, -1, -1, -1, 9, -1, -1, -1, 8, -1, 7, 6, -1, -1, -1, -1, 12, -1, 13, 17, -1, -1, 14, 18, -1, 21, -1, -1, -1], bMapB := [0, 1, 2, 3, 26], mMapB := [-1, -1, -1, -1, -1, -1, -1, 9, -1, -1, -1, 8, -1, 7, 6, -1, -1, -1, -1, 12, -1, 13, 17, -1, -1, 14, 18, -1, 21, -1, -1, -1] },
      { dim := 5, edgeMask := 1, det := 324, adjugate := [[189, 135, -54, -54, -54], [135, 189, -54, -54, -54], [-54, -54, 108, 0, 0], [-54, -54, 0, 108, 0], [-54, -54, 0, 0, 108]], bMapA := [0, 7, 1, 21, 22], mMapA := [-1, -1, -1, -1, 6, -1, -1, -1, 26, -1, -1, -1, -1, -1, -1, -1, 25, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 12], bMapB := [0, 7, 1, 21, 22], mMapB := [-1, -1, -1, -1, 6, -1, -1, -1, 26, -1, -1, -1, -1, -1, -1, -1, 25, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 12] },
      { dim := 5, edgeMask := 3, det := 162, adjugate := [[189, 108, 108, -81, -81], [108, 108, 54, -54, -54], [108, 54, 108, -54, -54], [-81, -54, -54, 81, 27], [-81, -54, -54, 27, 81]], bMapA := [0, 7, 8, 6, 24], mMapA := [-1, 11, -1, -1, -1, -1, -1, -1, -1, -1, 2, -1, 1, -1, 5, -1, -1, -1, 20, -1, 23, -1, 17, -1, -1, 16, -1, 12, -1, 13, -1, -1], bMapB := [0, 7, 8, 6, 24], mMapB := [-1, 11, -1, -1, -1, -1, -1, -1, -1, -1, 2, -1, 1, -1, 5, -1, -1, -1, 20, -1, 23, -1, 17, -1, -1, 16, -1, 12, -1, 13, -1, -1] },
      { dim := 5, edgeMask := 7, det := 162, adjugate := [[189, 81, 81, 81, -108], [81, 81, 27, 27, -54], [81, 27, 81, 27, -54], [81, 27, 27, 81, -54], [-108, -54, -54, -54, 108]], bMapA := [0, 7, 8, 9, 6], mMapA := [26, -1, -1, -1, -1, -1, 17, -1, -1, -1, 18, -1, 21, -1, -1, -1, -1, -1, -1, 12, -1, 13, 3, -1, -1, 14, 2, -1, 1, -1, -1, -1], bMapB := [0, 7, 8, 9, 6], mMapB := [26, -1, -1, -1, -1, -1, 17, -1, -1, -1, 18, -1, 21, -1, -1, -1, -1, -1, -1, 12, -1, 13, 3, -1, -1, 14, 2, -1, 1, -1, -1, -1] },
      { dim := 5, edgeMask := 15, det := 324, adjugate := [[189, 54, 54, 54, 54], [54, 108, 0, 0, 0], [54, 0, 108, 0, 0], [54, 0, 0, 108, 0], [54, 0, 0, 0, 108]], bMapA := [0, 7, 8, 9, 10], mMapA := [-1, -1, -1, 12, -1, 13, -1, -1, -1, 14, -1, -1, -1, -1, -1, -1, -1, 15, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1], bMapB := [0, 7, 8, 9, 10], mMapB := [-1, -1, -1, 12, -1, 13, -1, -1, -1, 14, -1, -1, -1, -1, -1, -1, -1, 15, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1] },
      { dim := 5, edgeMask := 21, det := 162, adjugate := [[108, 54, 0, 54, -54], [54, 108, 54, 0, -54], [0, 54, 81, -27, -27], [54, 0, -27, 81, -27], [-54, -54, -27, -27, 81]], bMapA := [0, 7, 2, 8, 24], mMapA := [-1, -1, -1, -1, 6, 11, -1, -1, 1, -1, 5, -1, -1, -1, -1, -1, -1, 16, 20, 12, -1, -1, -1, -1, -1, -1, -1, -1, 23, 13, 17, -1], bMapB := [0, 7, 2, 8, 24], mMapB := [-1, -1, -1, -1, 6, 11, -1, -1, 1, -1, 5, -1, -1, -1, -1, -1, -1, 16, 20, 12, -1, -1, -1, -1, -1, -1, -1, -1, 23, 13, 17, -1] },
      { dim := 5, edgeMask := 29, det := 162, adjugate := [[108, 0, -54, 54, 54], [0, 81, 54, -27, -27], [-54, 54, 108, -54, -54], [54, -27, -54, 81, 27], [54, -27, -54, 27, 81]], bMapA := [0, 7, 2, 8, 14], mMapA := [-1, -1, 18, 12, -1, -1, -1, -1, 1, -1, -1, -1, 21, 13, -1, -1, 26, -1, -1, -1, 6, 9, -1, -1, -1, -1, 3, -1, -1, -1, 17, -1], bMapB := [0, 7, 2, 8, 14], mMapB := [-1, -1, 18, 12, -1, -1, -1, -1, 1, -1, -1, -1, 21, 13, -1, -1, 26, -1, -1, -1, 6, 9, -1, -1, -1, -1, 3, -1, -1, -1, 17, -1] },
      { dim := 5, edgeMask := 62, det := 162, adjugate := [[81, 0, 27, 27, 27], [0, 108, 54, 54, -54], [27, 54, 81, 27, -27], [27, 54, 27, 81, -27], [27, -54, -27, -27, 81]], bMapA := [0, 1, 8, 9, 7], mMapA := [26, -1, 6, -1, -1, 13, -1, -1, -1, 14, -1, -1, 21, -1, -1, -1, -1, -1, -1, 12, 3, -1, 17, -1, 2, -1, 18, -1, -1, -1, -1, -1], bMapB := [0, 1, 8, 9, 7], mMapB := [26, -1, 6, -1, -1, 13, -1, -1, -1, 14, -1, -1, 21, -1, -1, -1, -1, -1, -1, 12, 3, -1, 17, -1, 2, -1, 18, -1, -1, -1, -1, -1] },
      { dim := 5, edgeMask := 126, det := 162, adjugate := [[108, 54, 54, 54, 54], [54, 108, 54, 54, 54], [54, 54, 81, 27, 27], [54, 54, 27, 81, 27], [54, 54, 27, 27, 81]], bMapA := [0, 1, 8, 9, 10], mMapA := [-1, -1, -1, -1, 23, 13, 17, -1, 25, 14, 18, -1, -1, -1, -1, -1, 26, 15, 19, -1, -1, -1, -1, -1, -1, -1, -1, -1, 5, -1, -1, -1], bMapB := [0, 1, 8, 9, 10], mMapB := [-1, -1, -1, -1, 23, 13, 17, -1, 25, 14, 18, -1, -1, -1, -1, -1, 26, 15, 19, -1, -1, -1, -1, -1, -1, -1, -1, -1, 5, -1, -1, -1] },
      { dim := 5, edgeMask := 220, det := 162, adjugate := [[81, -27, -27, 27, 27], [-27, 81, 27, -27, 27], [-27, 27, 81, 27, -27], [27, -27, 27, 81, -27], [27, 27, -27, -27, 81]], bMapA := [0, 1, 6, 13, 9], mMapA := [-1, 7, 17, -1, 3, -1, -1, 12, 26, -1, -1, 8, -1, -1, -1, -1, 21, -1, -1, -1, -1, 14, -1, -1, -1, -1, 18, -1, 2, -1, -1, -1], bMapB := [0, 1, 6, 13, 9], mMapB := [-1, 7, 17, -1, 3, -1, -1, 12, 26, -1, -1, 8, -1, -1, -1, -1, 21, -1, -1, -1, -1, 14, -1, -1, -1, -1, 18, -1, 2, -1, -1, -1] }
    ]
  | 6 => [
      { dim := 6, edgeMask := 0, det := 2187, adjugate := [[648, -81, -81, -81, -81, -81], [-81, 648, -81, -81, -81, -81], [-81, -81, 648, -81, -81, -81], [-81, -81, -81, 648, -81, -81], [-81, -81, -81, -81, 648, -81], [-81, -81, -81, -81, -81, 648]], bMapA := [0, 1, 2, 3, 4, 5], mMapA := [-1, -1, -1, 12, -1, 13, 17, -1, -1, 14, 18, -1, 21, -1, -1, -1, -1, 15, 19, -1, 22, -1, -1, -1, 24, -1, -1, -1, -1, -1, -1, 11, -1, 16, 20, -1, 23, -1, -1, -1, 25, -1, -1, -1, -1, -1, -1, 10, 26, -1, -1, -1, -1, -1, -1, 9, -1, -1, -1, 8, -1, 7, 6, -1], bMapB := [0, 1, 2, 3, 4, 5], mMapB := [-1, -1, -1, 12, -1, 13, 17, -1, -1, 14, 18, -1, 21, -1, -1, -1, -1, 15, 19, -1, 22, -1, -1, -1, 24, -1, -1, -1, -1, -1, -1, 11, -1, 16, 20, -1, 23, -1, -1, -1, 25, -1, -1, -1, -1, -1, -1, 10, 26, -1, -1, -1, -1, -1, -1, 9, -1, -1, -1, 8, -1, 7, 6, -1] },
      { dim := 6, edgeMask := 1, det := 972, adjugate := [[648, 486, -162, -162, -162, -162], [486, 648, -162, -162, -162, -162], [-162, -162, 324, 0, 0, 0], [-162, -162, 0, 324, 0, 0], [-162, -162, 0, 0, 324, 0], [-162, -162, 0, 0, 0, 324]], bMapA := [0, 7, 1, 21, 22, 23], mMapA := [-1, 13, -1, -1, 6, -1, 17, -1, 26, -1, 3, -1, -1, 9, -1, -1, 25, -1, 4, -1, -1, 10, -1, -1, -1, 16, -1, -1, -1, -1, 20, -1, 24, -1, 5, -1, -1, 11, -1, -1, -1, 15, -1, -1, -1, -1, 19, -1, -1, 14, -1, -1, -1, -1, 18, -1, -1, -1, 2, -1, -1, 8, -1, 12], bMapB := [0, 7, 1, 21, 22, 24], mMapB := [-1, -1, 5, -1, 6, 11, -1, -1, 26, 15, -1, -1, -1, -1, 19, -1, 25, 14, -1, -1, -1, -1, 18, -1, -1, -1, 2, -1, -1, 8, -1, -1, 23, 13, -1, -1, -1, -1, 17, -1, -1, -1, 3, -1, -1, 9, -1, -1, -1, -1, 4, -1, -1, 10, -1, -1, -1, 16, -1, -1, -1, -1, 20, 12] },
      { dim := 6, edgeMask := 3, det := 243, adjugate := [[648, 405, 405, -243, -243, -243], [405, 324, 243, -162, -162, -162], [405, 243, 324, -162, -162, -162], [-243, -162, -162, 162, 81, 81], [-243, -162, -162, 81, 162, 81], [-243, -162, -162, 81, 81, 162]], bMapA := [0, 7, 8, 6, 24, 25], mMapA := [26, -1, 18, -1, 21, -1, -1, -1, -1, 14, 2, -1, 1, -1, -1, -1, -1, 10, 20, -1, 23, -1, -1, -1, -1, 16, -1, -1, -1, -1, 4, -1, -1, 11, 19, -1, 22, -1, -1, -1, -1, 15, -1, -1, -1, -1, 5, -1, -1, 9, -1, -1, -1, -1, 17, -1, -1, -1, -1, 12, -1, 13, 3, -1], bMapB := [0, 7, 8, 6, 24, 25], mMapB := [26, -1, 18, -1, 21, -1, -1, -1, -1, 14, 2, -1, 1, -1, -1, -1, -1, 10, 20, -1, 23, -1, -1, -1, -1, 16, -1, -1, -1, -1, 4, -1, -1, 11, 19, -1, 22, -1, -1, -1, -1, 15, -1, -1, -1, -1, 5, -1, -1, 9, -1, -1, -1, -1, 17, -1, -1, -1, -1, 12, -1, 13, 3, -1] },
      { dim := 6, edgeMask := 15, det := 243, adjugate := [[648, 243, 243, 243, 243, -405], [243, 162, 81, 81, 81, -162], [243, 81, 162, 81, 81, -162], [243, 81, 81, 162, 81, -162], [243, 81, 81, 81, 162, -162], [-405, -162, -162, -162, -162, 324]], bMapA := [0, 7, 8, 9, 10, 6], mMapA := [-1, 11, 20, -1, 23, -1, 17, -1, 25, -1, 18, -1, 21, -1, -1, -1, 26, -1, 19, -1, 22, -1, -1, -1, 24, -1, -1, -1, -1, -1, -1, -1, -1, 16, -1, 12, -1, 13, -1, -1, -1, 14, -1, -1, -1, -1, 4, -1, -1, 15, -1, -1, -1, -1, 3, -1, -1, -1, 2, -1, 1, -1, 5, -1], bMapB := [0, 7, 8, 9, 10, 6], mMapB := [-1, 11, 20, -1, 23, -1, 17, -1, 25, -1, 18, -1, 21, -1, -1, -1, 26, -1, 19, -1, 22, -1, -1, -1, 24, -1, -1, -1, -1, -1, -1, -1, -1, 16, -1, 12, -1, 13, -1, -1, -1, 14, -1, -1, -1, -1, 4, -1, -1, 15, -1, -1, -1, -1, 3, -1, -1, -1, 2, -1, 1, -1, 5, -1] },
      { dim := 6, edgeMask := 31, det := 972, adjugate := [[648, 162, 162, 162, 162, 162], [162, 324, 0, 0, 0, 0], [162, 0, 324, 0, 0, 0], [162, 0, 0, 324, 0, 0], [162, 0, 0, 0, 324, 0], [162, 0, 0, 0, 0, 324]], bMapA := [0, 7, 8, 9, 10, 11], mMapA := [6, -1, -1, 12, -1, 13, 17, -1, -1, 14, 18, -1, 21, -1, -1, -1, -1, 15, 19, -1, 22, -1, -1, -1, 24, -1, -1, -1, -1, -1, 5, -1, -1, 16, 20, -1, 23, -1, -1, -1, 25, -1, -1, -1, -1, -1, 4, -1, 26, -1, -1, -1, -1, -1, 3, -1, -1, -1, 2, -1, 1, -1, -1, -1], bMapB := [0, 7, 8, 9, 10, 16], mMapB := [-1, -1, 20, 12, 23, 13, -1, -1, 25, 14, -1, -1, -1, -1, 4, -1, 26, 15, -1, -1, -1, -1, 3, -1, -1, -1, 2, -1, 1, -1, -1, -1, 6, 11, -1, -1, -1, -1, 17, -1, -1, -1, 18, -1, 21, -1, -1, -1, -1, -1, 19, -1, 22, -1, -1, -1, 24, -1, -1, -1, -1, -1, 5, -1] },
      { dim := 6, edgeMask := 37, det := 243, adjugate := [[324, 243, 81, 162, -162, -162], [243, 324, 162, 81, -162, -162], [81, 162, 162, 0, -81, -81], [162, 81, 0, 162, -81, -81], [-162, -162, -81, -81, 162, 81], [-162, -162, -81, -81, 81, 162]], bMapA := [0, 7, 2, 8, 24, 25], mMapA := [26, 14, 18, -1, 6, -1, -1, -1, 1, -1, -1, -1, 21, -1, -1, -1, -1, 16, 20, -1, -1, 10, -1, -1, -1, -1, 4, -1, 23, -1, -1, -1, -1, 15, 19, -1, -1, 11, -1, -1, -1, -1, 5, -1, 22, -1, -1, -1, -1, -1, -1, 12, -1, 9, -1, -1, -1, -1, 3, -1, -1, 13, 17, -1], bMapB := [0, 7, 2, 8, 24, 25], mMapB := [26, 14, 18, -1, 6, -1, -1, -1, 1, -1, -1, -1, 21, -1, -1, -1, -1, 16, 20, -1, -1, 10, -1, -1, -1, -1, 4, -1, 23, -1, -1, -1, -1, 15, 19, -1, -1, 11, -1, -1, -1, -1, 5, -1, 22, -1, -1, -1, -1, -1, -1, 12, -1, 9, -1, -1, -1, -1, 3, -1, -1, 13, 17, -1] },
      { dim := 6, edgeMask := 45, det := 243, adjugate := [[324, 81, -81, 162, 162, -162], [81, 162, 81, 0, 0, -81], [-81, 81, 162, -81, -81, 0], [162, 0, -81, 162, 81, -81], [162, 0, -81, 81, 162, -81], [-162, -81, 0, -81, -81, 162]], bMapA := [0, 7, 2, 8, 14, 24], mMapA := [25, 15, 18, -1, -1, 11, -1, -1, 1, -1, 5, -1, 21, -1, -1, -1, 26, -1, 19, -1, 6, -1, -1, -1, -1, -1, -1, -1, 22, -1, -1, -1, -1, 16, -1, 12, -1, 10, -1, -1, -1, -1, 4, -1, -1, 13, -1, -1, -1, -1, 20, -1, -1, 9, -1, -1, -1, -1, 3, -1, 23, -1, 17, -1], bMapB := [0, 7, 2, 8, 14, 24], mMapB := [25, 15, 18, -1, -1, 11, -1, -1, 1, -1, 5, -1, 21, -1, -1, -1, 26, -1, 19, -1, 6, -1, -1, -1, -1, -1, -1, -1, 22, -1, -1, -1, -1, 16, -1, 12, -1, 10, -1, -1, -1, -1, 4, -1, -1, 13, -1, -1, -1, -1, 20, -1, -1, 9, -1, -1, -1, -1, 3, -1, 23, -1, 17, -1] },
      { dim := 6, edgeMask := 61, det := 243, adjugate := [[324, -81, -243, 162, 162, 162], [-81, 162, 162, -81, -81, -81], [-243, 162, 324, -162, -162, -162], [162, -81, -162, 162, 81, 81], [162, -81, -162, 81, 162, 81], [162, -81, -162, 81, 81, 162]], bMapA := [0, 7, 2, 8, 14, 15], mMapA := [24, 16, -1, 12, -1, 11, -1, -1, 1, -1, 5, -1, -1, 13, -1, -1, 26, -1, 19, -1, -1, 9, -1, -1, -1, -1, 3, -1, 22, -1, -1, -1, 25, -1, 18, -1, -1, 10, -1, -1, -1, -1, 4, -1, 21, -1, -1, -1, -1, -1, 20, -1, 6, -1, -1, -1, -1, -1, -1, -1, 23, -1, 17, -1], bMapB := [0, 7, 2, 8, 14, 15], mMapB := [24, 16, -1, 12, -1, 11, -1, -1, 1, -1, 5, -1, -1, 13, -1, -1, 26, -1, 19, -1, -1, 9, -1, -1, -1, -1, 3, -1, 22, -1, -1, -1, 25, -1, 18, -1, -1, 10, -1, -1, -1, -1, 4, -1, 21, -1, -1, -1, -1, -1, 20, -1, 6, -1, -1, -1, -1, -1, -1, -1, 23, -1, 17, -1] },
      { dim := 6, edgeMask := 126, det := 243, adjugate := [[162, -81, 0, 0, 81, 81], [-81, 324, 162, 162, -162, -162], [0, 162, 162, 81, -81, -81], [0, 162, 81, 162, -81, -81], [81, -162, -81, -81, 162, 81], [81, -162, -81, -81, 81, 162]], bMapA := [0, 1, 8, 9, 7, 15], mMapA := [26, 16, -1, 11, 22, 13, -1, -1, 24, 14, -1, -1, -1, -1, -1, -1, -1, -1, 19, 12, 3, -1, -1, -1, 2, -1, -1, -1, 5, -1, -1, -1, -1, -1, 6, 10, 23, -1, -1, -1, 25, -1, -1, -1, 21, -1, -1, -1, -1, -1, 20, -1, -1, -1, 17, -1, -1, -1, 18, -1, 4, -1, -1, -1], bMapB := [0, 1, 8, 9, 7, 15], mMapB := [26, 16, -1, 11, 22, 13, -1, -1, 24, 14, -1, -1, -1, -1, -1, -1, -1, -1, 19, 12, 3, -1, -1, -1, 2, -1, -1, -1, 5, -1, -1, -1, -1, -1, 6, 10, 23, -1, -1, -1, 25, -1, -1, -1, 21, -1, -1, -1, -1, -1, 20, -1, -1, -1, 17, -1, -1, -1, 18, -1, 4, -1, -1, -1] },
      { dim := 6, edgeMask := 254, det := 243, adjugate := [[162, 81, 81, 81, 81, 0], [81, 324, 162, 162, 162, -162], [81, 162, 162, 81, 81, -81], [81, 162, 81, 162, 81, -81], [81, 162, 81, 81, 162, -81], [0, -162, -81, -81, -81, 162]], bMapA := [0, 1, 8, 9, 10, 7], mMapA := [-1, 16, 6, 11, 23, 13, -1, -1, 25, 14, -1, -1, 21, -1, -1, -1, 26, 15, -1, -1, 22, -1, -1, -1, 24, -1, -1, -1, -1, -1, -1, -1, -1, -1, 20, 12, -1, -1, 17, -1, -1, -1, 18, -1, 4, -1, -1, -1, -1, -1, 19, -1, 3, -1, -1, -1, 2, -1, -1, -1, 5, -1, -1, -1], bMapB := [0, 1, 8, 9, 10, 7], mMapB := [-1, 16, 6, 11, 23, 13, -1, -1, 25, 14, -1, -1, 21, -1, -1, -1, 26, 15, -1, -1, 22, -1, -1, -1, 24, -1, -1, -1, -1, -1, -1, -1, -1, -1, 20, 12, -1, -1, 17, -1, -1, -1, 18, -1, 4, -1, -1, -1, -1, -1, 19, -1, 3, -1, -1, -1, 2, -1, -1, -1, 5, -1, -1, -1] },
      { dim := 6, edgeMask := 510, det := 243, adjugate := [[324, 243, 162, 162, 162, 162], [243, 324, 162, 162, 162, 162], [162, 162, 162, 81, 81, 81], [162, 162, 81, 162, 81, 81], [162, 162, 81, 81, 162, 81], [162, 162, 81, 81, 81, 162]], bMapA := [0, 1, 8, 9, 10, 11], mMapA := [-1, 7, 6, 12, -1, 13, 17, -1, -1, 14, 18, -1, 21, -1, -1, -1, -1, 15, 19, -1, 22, -1, -1, -1, 24, -1, -1, -1, 5, -1, -1, -1, -1, 16, 20, -1, 23, -1, -1, -1, 25, -1, -1, -1, 4, -1, -1, -1, 26, -1, -1, -1, 3, -1, -1, -1, 2, -1, -1, -1, -1, -1, -1, -1], bMapB := [0, 1, 8, 9, 10, 11], mMapB := [-1, 7, 6, 12, -1, 13, 17, -1, -1, 14, 18, -1, 21, -1, -1, -1, -1, 15, 19, -1, 22, -1, -1, -1, 24, -1, -1, -1, 5, -1, -1, -1, -1, 16, 20, -1, 23, -1, -1, -1, 25, -1, -1, -1, 4, -1, -1, -1, 26, -1, -1, -1, 3, -1, -1, -1, 2, -1, -1, -1, -1, -1, -1, -1] },
      { dim := 6, edgeMask := 684, det := 243, adjugate := [[162, 0, 0, 81, 81, -81], [0, 162, 81, 0, 81, -81], [0, 81, 162, 81, 0, -81], [81, 0, 81, 162, 0, -81], [81, 81, 0, 0, 162, -81], [-81, -81, -81, -81, -81, 162]], bMapA := [0, 1, 6, 13, 9, 22], mMapA := [23, 7, 17, 11, 3, 15, -1, -1, 26, -1, 19, -1, -1, -1, -1, -1, 21, -1, -1, -1, 5, -1, -1, -1, 24, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 10, -1, 16, -1, 12, -1, -1, 20, 8, -1, -1, -1, -1, -1, -1, -1, -1, 4, 14, -1, -1, 25, -1, 18, -1, 2, -1, -1, -1], bMapB := [0, 1, 6, 13, 9, 22], mMapB := [23, 7, 17, 11, 3, 15, -1, -1, 26, -1, 19, -1, -1, -1, -1, -1, 21, -1, -1, -1, 5, -1, -1, -1, 24, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 10, -1, 16, -1, 12, -1, -1, 20, 8, -1, -1, -1, -1, -1, -1, -1, -1, 4, 14, -1, -1, 25, -1, 18, -1, 2, -1, -1, -1] },
      { dim := 6, edgeMask := 693, det := 243, adjugate := [[162, 0, 0, 81, -81, 81], [0, 162, 81, 0, 81, -81], [0, 81, 162, 81, 0, -81], [81, 0, 81, 162, -81, 0], [-81, 81, 0, -81, 162, -81], [81, -81, -81, 0, -81, 162]], bMapA := [0, 7, 2, 9, 3, 15], mMapA := [26, 16, 19, 12, 22, 13, -1, -1, 1, -1, 5, -1, -1, -1, -1, -1, -1, 8, -1, -1, -1, 11, -1, -1, 24, 14, -1, -1, -1, -1, -1, -1, -1, -1, 20, -1, 23, -1, 17, -1, -1, -1, 4, -1, -1, -1, -1, -1, -1, -1, -1, -1, 6, 10, -1, -1, 25, -1, 18, -1, 21, -1, -1, -1], bMapB := [0, 7, 2, 9, 3, 15], mMapB := [26, 16, 19, 12, 22, 13, -1, -1, 1, -1, 5, -1, -1, -1, -1, -1, -1, 8, -1, -1, -1, 11, -1, -1, 24, 14, -1, -1, -1, -1, -1, -1, -1, -1, 20, -1, 23, -1, 17, -1, -1, -1, 4, -1, -1, -1, -1, -1, -1, -1, -1, -1, 6, 10, -1, -1, 25, -1, 18, -1, 21, -1, -1, -1] },
      { dim := 6, edgeMask := 956, det := 243, adjugate := [[162, 0, -81, 0, 81, 81], [0, 162, 0, -81, 81, 81], [-81, 0, 162, 81, -81, -81], [0, -81, 81, 162, -81, -81], [81, 81, -81, -81, 162, 81], [81, 81, -81, -81, 81, 162]], bMapA := [0, 1, 6, 13, 9, 10], mMapA := [23, 7, 17, 11, -1, 16, -1, 12, -1, -1, 20, 8, -1, -1, -1, -1, 21, -1, -1, -1, 4, 14, -1, -1, 25, -1, 18, -1, -1, -1, -1, -1, 22, -1, -1, -1, 3, 15, -1, -1, 26, -1, 19, -1, -1, -1, -1, -1, -1, -1, -1, -1, 5, -1, -1, -1, 24, -1, -1, -1, 2, -1, -1, -1], bMapB := [0, 1, 6, 13, 9, 10], mMapB := [23, 7, 17, 11, -1, 16, -1, 12, -1, -1, 20, 8, -1, -1, -1, -1, 21, -1, -1, -1, 4, 14, -1, -1, 25, -1, 18, -1, -1, -1, -1, -1, 22, -1, -1, -1, 3, 15, -1, -1, 26, -1, 19, -1, -1, -1, -1, -1, -1, -1, -1, -1, 5, -1, -1, -1, 24, -1, -1, -1, 2, -1, -1, -1] },
      { dim := 6, edgeMask := 2012, det := 243, adjugate := [[162, 81, 0, 81, 81, 81], [81, 162, 0, 81, 81, 81], [0, 0, 162, 81, 81, -81], [81, 81, 81, 162, 81, 0], [81, 81, 81, 81, 162, 0], [81, 81, -81, 0, 0, 162]], bMapA := [0, 1, 2, 9, 10, 8], mMapA := [-1, 16, 20, 12, -1, 7, 6, 11, 25, 14, 18, -1, -1, -1, -1, -1, 26, 15, 19, -1, -1, -1, -1, -1, 24, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 23, 13, 17, -1, 4, -1, -1, -1, 21, -1, -1, -1, 3, -1, -1, -1, 22, -1, -1, -1, 5, -1, -1, -1, -1, -1, -1, -1], bMapB := [0, 1, 2, 9, 10, 8], mMapB := [-1, 16, 20, 12, -1, 7, 6, 11, 25, 14, 18, -1, -1, -1, -1, -1, 26, 15, 19, -1, -1, -1, -1, -1, 24, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 23, 13, 17, -1, 4, -1, -1, -1, 21, -1, -1, -1, 3, -1, -1, -1, 22, -1, -1, -1, 5, -1, -1, -1, -1, -1, -1, -1] }
    ]
  | _ => []

/-- Stepwise transition table from a canonical `(d - 1)`-class and extension mask `0..2^(d-1)-1`
to `some (nextClassIdx, perm)` when positive-definite, or `none` when non-positive-definite. -/
def stepTransitions (d : Nat) : List (List (Option (Nat × List Nat))) :=
  match d with
  | 2 => [
      [some (0, [0, 1]), some (1, [0, 1])]
    ]
  | 3 => [
      [some (0, [0, 1, 2]), some (1, [0, 2, 1]), some (1, [1, 2, 0]), some (2, [2, 0, 1])],
      [some (1, [0, 1, 2]), some (2, [0, 1, 2]), some (2, [1, 0, 2]), none]
    ]
  | 4 => [
      [some (0, [0, 1, 2, 3]), some (1, [0, 3, 1, 2]), some (1, [1, 3, 0, 2]), some (2, [3, 0, 1, 2]), some (1, [2, 3, 0, 1]), some (2, [3, 0, 2, 1]), some (2, [3, 1, 2, 0]), some (3, [3, 0, 1, 2])],
      [some (1, [0, 1, 2, 3]), some (2, [0, 1, 3, 2]), some (2, [1, 0, 3, 2]), none, none, some (4, [0, 3, 2, 1]), some (4, [1, 3, 2, 0]), none],
      [some (2, [0, 1, 2, 3]), some (3, [0, 1, 2, 3]), some (4, [0, 1, 3, 2]), none, some (4, [0, 2, 3, 1]), none, some (5, [0, 3, 1, 2]), none]
    ]
  | 5 => [
      [some (0, [0, 1, 2, 3, 4]), some (1, [0, 4, 1, 2, 3]), some (1, [1, 4, 0, 2, 3]), some (2, [4, 0, 1, 2, 3]), some (1, [2, 4, 0, 1, 3]), some (2, [4, 0, 2, 1, 3]), some (2, [4, 1, 2, 0, 3]), some (3, [4, 0, 1, 2, 3]), some (1, [3, 4, 0, 1, 2]), some (2, [4, 0, 3, 1, 2]), some (2, [4, 1, 3, 0, 2]), some (3, [4, 0, 1, 3, 2]), some (2, [4, 2, 3, 0, 1]), some (3, [4, 0, 2, 3, 1]), some (3, [4, 1, 2, 3, 0]), some (4, [4, 0, 1, 2, 3])],
      [some (1, [0, 1, 2, 3, 4]), some (2, [0, 1, 4, 2, 3]), some (2, [1, 0, 4, 2, 3]), none, none, some (5, [0, 4, 2, 1, 3]), some (5, [1, 4, 2, 0, 3]), none, none, some (5, [0, 4, 3, 1, 2]), some (5, [1, 4, 3, 0, 2]), none, none, some (6, [4, 0, 1, 2, 3]), some (6, [4, 1, 0, 2, 3]), none],
      [some (2, [0, 1, 2, 3, 4]), some (3, [0, 1, 2, 4, 3]), some (5, [0, 1, 4, 2, 3]), none, some (5, [0, 2, 4, 1, 3]), none, none, none, none, some (6, [0, 4, 3, 1, 2]), none, none, none, none, some (7, [4, 0, 1, 2, 3]), none],
      [some (3, [0, 1, 2, 3, 4]), some (4, [0, 1, 2, 3, 4]), some (6, [0, 1, 4, 2, 3]), none, some (6, [0, 2, 4, 1, 3]), none, some (7, [0, 4, 1, 2, 3]), none, some (6, [0, 3, 4, 1, 2]), none, some (7, [0, 4, 1, 3, 2]), none, some (7, [0, 4, 2, 3, 1]), none, some (8, [0, 4, 1, 2, 3]), none],
      [some (5, [0, 1, 2, 3, 4]), some (6, [0, 1, 2, 3, 4]), some (6, [1, 0, 3, 2, 4]), none, none, some (7, [0, 2, 1, 4, 3]), none, none, none, none, some (7, [1, 3, 0, 4, 2]), none, some (9, [0, 2, 4, 3, 1]), none, none, none],
      [none, some (7, [0, 1, 2, 3, 4]), some (7, [1, 0, 2, 3, 4]), some (8, [0, 1, 2, 3, 4]), some (7, [2, 3, 0, 1, 4]), none, none, none, some (7, [3, 2, 0, 1, 4]), none, none, none, some (8, [2, 3, 0, 1, 4]), none, none, none]
    ]
  | 6 => [
      [some (0, [0, 1, 2, 3, 4, 5]), some (1, [0, 5, 1, 2, 3, 4]), some (1, [1, 5, 0, 2, 3, 4]), some (2, [5, 0, 1, 2, 3, 4]), some (1, [2, 5, 0, 1, 3, 4]), some (2, [5, 0, 2, 1, 3, 4]), some (2, [5, 1, 2, 0, 3, 4]), none, some (1, [3, 5, 0, 1, 2, 4]), some (2, [5, 0, 3, 1, 2, 4]), some (2, [5, 1, 3, 0, 2, 4]), none, some (2, [5, 2, 3, 0, 1, 4]), none, none, some (3, [5, 0, 1, 2, 3, 4]), some (1, [4, 5, 0, 1, 2, 3]), some (2, [5, 0, 4, 1, 2, 3]), some (2, [5, 1, 4, 0, 2, 3]), none, some (2, [5, 2, 4, 0, 1, 3]), none, none, some (3, [5, 0, 1, 2, 4, 3]), some (2, [5, 3, 4, 0, 1, 2]), none, none, some (3, [5, 0, 1, 3, 4, 2]), none, some (3, [5, 0, 2, 3, 4, 1]), some (3, [5, 1, 2, 3, 4, 0]), some (4, [5, 0, 1, 2, 3, 4])],
      [some (1, [0, 1, 2, 3, 4, 5]), some (2, [0, 1, 5, 2, 3, 4]), some (2, [1, 0, 5, 2, 3, 4]), none, none, some (5, [0, 5, 2, 1, 3, 4]), some (5, [1, 5, 2, 0, 3, 4]), none, none, some (5, [0, 5, 3, 1, 2, 4]), some (5, [1, 5, 3, 0, 2, 4]), none, none, some (6, [5, 0, 1, 2, 3, 4]), some (6, [5, 1, 0, 2, 3, 4]), none, none, some (5, [0, 5, 4, 1, 2, 3]), some (5, [1, 5, 4, 0, 2, 3]), none, none, some (6, [5, 0, 1, 2, 4, 3]), some (6, [5, 1, 0, 2, 4, 3]), none, none, some (6, [5, 0, 1, 3, 4, 2]), some (6, [5, 1, 0, 3, 4, 2]), none, none, some (7, [5, 0, 1, 2, 3, 4]), some (7, [5, 1, 0, 2, 3, 4]), none],
      [some (2, [0, 1, 2, 3, 4, 5]), none, some (5, [0, 1, 5, 2, 3, 4]), none, some (5, [0, 2, 5, 1, 3, 4]), none, none, none, none, some (6, [0, 5, 3, 1, 2, 4]), none, none, none, none, none, none, none, some (6, [0, 5, 4, 1, 2, 3]), none, none, none, none, none, none, none, none, none, none, none, none, some (8, [5, 0, 1, 2, 3, 4]), none],
      [none, some (3, [0, 1, 2, 3, 5, 4]), some (6, [0, 1, 5, 2, 3, 4]), none, some (6, [0, 2, 5, 1, 3, 4]), none, none, none, some (6, [0, 3, 5, 1, 2, 4]), none, none, none, none, none, none, none, none, some (7, [0, 5, 4, 1, 2, 3]), none, none, none, none, none, none, none, none, none, none, none, none, some (9, [5, 0, 1, 2, 3, 4]), none],
      [some (3, [0, 1, 2, 3, 4, 5]), some (4, [0, 1, 2, 3, 4, 5]), some (7, [0, 1, 5, 2, 3, 4]), none, some (7, [0, 2, 5, 1, 3, 4]), none, some (8, [0, 5, 1, 2, 3, 4]), none, some (7, [0, 3, 5, 1, 2, 4]), none, some (8, [0, 5, 1, 3, 2, 4]), none, some (8, [0, 5, 2, 3, 1, 4]), none, some (9, [0, 5, 1, 2, 3, 4]), none, some (7, [0, 4, 5, 1, 2, 3]), none, some (8, [0, 5, 1, 4, 2, 3]), none, some (8, [0, 5, 2, 4, 1, 3]), none, some (9, [0, 5, 1, 2, 4, 3]), none, some (8, [0, 5, 3, 4, 1, 2]), none, some (9, [0, 5, 1, 3, 4, 2]), none, some (9, [0, 5, 2, 3, 4, 1]), none, some (10, [0, 5, 1, 2, 3, 4]), none],
      [some (5, [0, 1, 2, 3, 4, 5]), some (6, [0, 1, 2, 3, 5, 4]), some (6, [1, 0, 3, 2, 5, 4]), none, none, none, none, none, none, none, none, none, some (11, [0, 2, 5, 3, 1, 4]), none, none, none, none, none, none, none, none, some (12, [0, 5, 2, 1, 4, 3]), none, none, none, none, some (12, [1, 5, 3, 0, 4, 2]), none, none, none, none, none],
      [some (6, [0, 1, 2, 3, 4, 5]), some (7, [0, 1, 2, 3, 4, 5]), none, none, none, some (8, [0, 2, 1, 5, 3, 4]), none, none, none, none, some (12, [0, 1, 5, 3, 2, 4]), none, none, none, none, none, none, none, some (12, [0, 1, 5, 4, 2, 3]), none, none, none, none, none, none, none, none, none, some (13, [0, 5, 2, 1, 3, 4]), none, none, none],
      [none, some (8, [0, 1, 2, 3, 4, 5]), none, some (9, [0, 1, 2, 3, 5, 4]), some (12, [0, 2, 1, 3, 5, 4]), none, none, none, some (12, [0, 3, 1, 2, 5, 4]), none, none, none, none, none, none, none, none, none, some (13, [0, 1, 5, 4, 2, 3]), none, none, none, none, none, none, none, none, none, some (14, [0, 5, 1, 2, 3, 4]), none, none, none],
      [none, some (9, [0, 1, 2, 3, 4, 5]), some (9, [1, 0, 2, 3, 4, 5]), some (10, [0, 1, 2, 3, 4, 5]), none, none, none, none, none, none, none, none, some (14, [0, 1, 5, 2, 3, 4]), none, none, none, none, none, none, none, some (14, [0, 1, 5, 2, 4, 3]), none, none, none, some (14, [0, 1, 5, 3, 4, 2]), none, none, none, none, none, none, none],
      [some (11, [0, 1, 2, 3, 4, 5]), none, none, some (13, [0, 1, 2, 3, 4, 5]), none, some (13, [0, 2, 1, 4, 3, 5]), none, none, none, none, some (13, [1, 3, 0, 4, 2, 5]), none, none, none, none, none, none, none, none, none, some (13, [2, 4, 0, 3, 1, 5]), none, none, none, some (13, [3, 4, 1, 2, 0, 5]), none, none, none, none, none, none, none]
    ]
  | _ => []

/-- Closed-form lexicographic pair bit index for `0 ≤ a < b < d`:
`a * d - a * (a + 1) / 2 + (b - a - 1)`. -/
def pairBitIndex (d a b : Nat) : Nat :=
  a * d - a * (a + 1) / 2 + (b - a - 1)

/-- Adjacency of `(i, j)` in a `d`-vertex graph encoded by `edgeMask`. -/
def maskAdj (d edgeMask i j : Nat) : Bool :=
  if i == j then false
  else
    let a := if i < j then i else j
    let b := if i < j then j else i
    ((edgeMask >>> pairBitIndex d a b) &&& 1) == 1

/-- `{4; 1, -2}` Gram entry of a `d`-vertex graph encoded by `edgeMask`. -/
def maskGram (d edgeMask i j : Nat) : Int :=
  if i == j then 4 else if maskAdj d edgeMask i j then -2 else 1

/-- `{1, -2}` vector entry at coordinate `b` of an extension mask `vm`. -/
def extVecEntry (vm b : Nat) : Int :=
  if ((vm >>> b) &&& 1) == 1 then -2 else 1

/-- Matrix-vector product `M * v` as a `List Int` of length `d`. -/
def matVecList (d : Nat) (M : List (List Int)) (v : Nat → Int) : List Int :=
  (List.range d).map fun i =>
    let row := listGet M i []
    (List.range d).foldl (fun acc j => acc + listGet row j 0 * v j) 0

/-- Dot product of `u : Nat → Int` with a precomputed `List Int` `Mv`. -/
def dotVecList : Nat → (Nat → Int) → List Int → Int
  | _, _, [] => 0
  | i, u, x :: xs => u i * x + dotVecList (i + 1) u xs

/-- Bilinear form `uᵀ M v` on lists of dimension `d`. -/
def quadBilin (d : Nat) (M : List (List Int)) (u v : Nat → Int) : Int :=
  dotVecList 0 u (matVecList d M v)

/-- Verify a single canonical class `c` at dimension `d`. -/
def checkSingleCanonClass (d : Nat) (c : CanonPDClass) : Bool :=
  let rD := List.range d
  let detOk := c.dim == d && c.det > 0 && c.adjugate.length == d &&
    c.adjugate.all fun row => row.length == d
  let invOk := rD.all fun i =>
    let rowI := listGet c.adjugate i []
    rD.all fun j =>
      let s1 := rD.foldl (fun acc k => acc + listGet rowI k 0 * maskGram d c.edgeMask k j) 0
      let target := if i == j then c.det else 0
      s1 == target && listGet rowI j 0 == listGet (listGet c.adjugate j []) i 0
  let masks := List.range (1 <<< d)
  let validPairs : List (Nat × List Int) := masks.filterMap fun vm =>
    let mv := matVecList d c.adjugate (extVecEntry vm)
    if dotVecList 0 (extVecEntry vm) mv == 4 * c.det then some (vm, mv) else none
  let sizeOk := if d <= 5 then d + validPairs.length <= 15 else true
  let checkSide (bMap : List Nat) (mMap : List Int) : Bool :=
    bMap.length == d && mMap.length == (1 <<< d) &&
    rD.all (fun i => listGet bMap i 27 < 27) &&
    rD.all (fun i => rD.all fun j =>
      if i >= j then true
      else
        let u := listGet bMap i 0
        let v := listGet bMap j 0
        (u != v) && (cubicAdjNat u v == maskAdj d c.edgeMask i j)) &&
    validPairs.all (fun (vm, w1) =>
      let mv := listGet mMap vm (-1)
      if mv < 0 then true
      else
        let u := mv.toNat
        u < 27 &&
        rD.all (fun i =>
          let v := listGet bMap i 0
          (u != v) && (cubicAdjNat u v == (((vm >>> i) &&& 1) == 1))) &&
        validPairs.all fun (vm2, _) =>
          if vm >= vm2 then true
          else
            let mv2 := listGet mMap vm2 (-1)
            if mv2 < 0 then true
            else
              let v2 := mv2.toNat
              let ip := dotVecList 0 (extVecEntry vm2) w1
              (u != v2) &&
              ((ip == -2 * c.det && cubicAdjNat u v2) ||
               (ip == c.det && !cubicAdjNat u v2)))
  let sameSide := c.bMapA == c.bMapB && c.mMapA == c.mMapB
  let sideBOk := if sameSide then true else checkSide c.bMapB c.mMapB
  let disjOk := if sameSide then
    validPairs.all fun (vm1, _) => listGet c.mMapA vm1 (-1) >= 0
  else
    validPairs.all fun (vm1, w1) =>
      if listGet c.mMapA vm1 (-1) >= 0 then true
      else
        listGet c.mMapB vm1 (-1) >= 0 &&
        validPairs.all fun (vm2, _) =>
          let ip := dotVecList 0 (extVecEntry vm2) w1
          if ip == c.det || ip == -2 * c.det then listGet c.mMapB vm2 (-1) >= 0
          else true
  detOk && invOk && sizeOk && checkSide c.bMapA c.mMapA && sideBOk && disjOk

/-- Verify all canonical classes at dimension `d ∈ {1, 2, 3, 4, 5, 6}`. -/
def checkCanonDim (d : Nat) : Bool :=
  (canonClasses d).all (checkSingleCanonClass d)

theorem checkCanonDim_one : checkCanonDim 1 = true := by decide
theorem checkCanonDim_two : checkCanonDim 2 = true := by decide
theorem checkCanonDim_three : checkCanonDim 3 = true := by decide
theorem checkCanonDim_four : checkCanonDim 4 = true := by decide
theorem checkCanonDim_five : checkCanonDim 5 = true := by decide
theorem checkCanonDim_six : checkCanonDim 6 = true := by decide

/-- Verify all stepwise transitions `d - 1 → d` (`d = 2..6`). -/
def checkTransitionsDim (d : Nat) : Bool :=
  let prevs := canonClasses (d - 1)
  let currs := canonClasses d
  let trans := stepTransitions d
  trans.length == prevs.length &&
  (List.range prevs.length).all fun cIdx =>
    let cPrev := listGet prevs cIdx dummyCanonClass
    let row := listGet trans cIdx []
    row.length == (1 <<< (d - 1)) &&
    (List.range (1 <<< (d - 1))).all fun ext =>
      let gEntry (i j : Nat) : Int :=
        if i == j then 4
        else if i < d - 1 && j < d - 1 then maskGram (d - 1) cPrev.edgeMask i j
        else if i == d - 1 then extVecEntry ext j
        else extVecEntry ext i
      match listGet row ext none with
      | none =>
        let x (k : Nat) : Int :=
          if k < d - 1 then
            - ((List.range (d - 1)).foldl (fun acc l =>
                acc + listGet (listGet cPrev.adjugate k []) l 0 * extVecEntry ext l) 0)
          else cPrev.det
        let q := (List.range d).foldl (fun acc i =>
          acc + (List.range d).foldl (fun acc2 j => acc2 + x i * gEntry i j * x j) 0) 0
        cPrev.det > 0 && q <= 0
      | some (tIdx, perm) =>
        tIdx < currs.length &&
        let cNext := listGet currs tIdx dummyCanonClass
        perm.length == d &&
        (List.range d).all (fun k => perm.any (fun p => p == k)) &&
        (List.range d).all fun i => (List.range d).all fun j =>
          gEntry (listGet perm i 0) (listGet perm j 0) == maskGram d cNext.edgeMask i j

theorem checkTransitionsDim_two : checkTransitionsDim 2 = true := by decide
theorem checkTransitionsDim_three : checkTransitionsDim 3 = true := by decide
theorem checkTransitionsDim_four : checkTransitionsDim 4 = true := by decide
theorem checkTransitionsDim_five : checkTransitionsDim 5 = true := by decide
theorem checkTransitionsDim_six : checkTransitionsDim 6 = true := by decide


/-- Exact `27 × 7` integer interpolation matrix `P2` reconstructing `2 • y` on `0..26` from its
first `7` coordinates `0..6` for every `y ∈ range(K_sig)`. -/
def cubicInterpP2 : List (List Int) := [
  [2, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0],
  [0, 0, 0, 2, 0, 0, 0],
  [0, 0, 0, 0, 2, 0, 0],
  [0, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 2],
  [-2, 2, 0, 0, 0, 0, 2],
  [-2, 0, 2, 0, 0, 0, 2],
  [-2, 0, 0, 2, 0, 0, 2],
  [-2, 0, 0, 0, 2, 0, 2],
  [-2, 0, 0, 0, 0, 2, 2],
  [-2, -1, 1, 1, 1, 1, 1],
  [-2, 1, -1, 1, 1, 1, 1],
  [-2, 1, 1, -1, 1, 1, 1],
  [-2, 1, 1, 1, -1, 1, 1],
  [-2, 1, 1, 1, 1, -1, 1],
  [0, -1, -1, 1, 1, 1, 1],
  [0, -1, 1, -1, 1, 1, 1],
  [0, -1, 1, 1, -1, 1, 1],
  [0, -1, 1, 1, 1, -1, 1],
  [0, 1, -1, -1, 1, 1, 1],
  [0, 1, -1, 1, -1, 1, 1],
  [0, 1, -1, 1, 1, -1, 1],
  [0, 1, 1, -1, -1, 1, 1],
  [0, 1, 1, -1, 1, -1, 1],
  [0, 1, 1, 1, -1, -1, 1]
]

/-- Kernel check that:
1. `P2 * K_sig[0..6, :] = 2 * K_sig` and every row sum of `K_sig` equals `18`;
2. among all `2^7 = 128` `(0, 1)` assignments on coordinates `0..6`, only `0` (mask `0`) and `1`
   (mask `127`) produce `(0, 1)` values (`2 * y_v ∈ {0, 2}`) on all `27` coordinates. -/
def checkCubicInterpAndAllBinary : Bool :=
  let verts := List.range 27
  let pivs := List.range 7
  let rowSumOk := verts.all fun u =>
    (verts.foldl (fun acc w => acc + cubicKNat u w) 0) == 18
  let interpOk := verts.all fun u =>
    let rowP := listGet cubicInterpP2 u []
    rowP.length == 7 &&
    verts.all fun w =>
      let s := pivs.foldl (fun acc p => acc + listGet rowP p 0 * cubicKNat p w) 0
      s == 2 * cubicKNat u w
  let binOk := (List.range 128).all fun mask =>
    let allBin := verts.all fun u =>
      let rowP := listGet cubicInterpP2 u []
      let val2 := pivs.foldl (fun acc p =>
        acc + listGet rowP p 0 * (if ((mask >>> p) &&& 1) == 1 then (1 : Int) else 0)) 0
      val2 == 0 || val2 == 2
    if allBin then mask == 0 || mask == 127 else true
  rowSumOk && interpOk && binOk

theorem checkCubicInterpAndAllBinary_true : checkCubicInterpAndAllBinary = true := by decide

end TruthMines.ConwayNinetyNineGraph
