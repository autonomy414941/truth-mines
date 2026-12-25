module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Statements for Pair Covering Number Partition Bounds and Exact Values

Defines `IsPairCover`, `IsCovering`, `coveringNumber`, and `boundTable`, together with the settled
headline claims: the general partition bound, the exact affine-plane interval and endpoint gap, the
double-replication family and gap, the 355-entry Schönheim-lifted lower-bound table, and 18 exact
pair covering numbers.
-/

@[expose] public section

namespace TruthMines.Results.PairCoveringBounds

open Finset

/-- A family of `k`-sets covering every pair of distinct points at least `lam` times. -/
def IsPairCover {v b : ℕ} (B : Fin b → Finset (Fin v)) (k lam : ℕ) : Prop :=
  (∀ j, (B j).card = k) ∧
    ∀ x y : Fin v, x ≠ y → lam ≤ (univ.filter fun j => x ∈ B j ∧ y ∈ B j).card

/-- An indexed family of blocks of size `k` covers every `t`-set. -/
def IsCovering {v b : ℕ} (B : Fin b → Finset (Fin v)) (k t : ℕ) : Prop :=
  (∀ j, (B j).card = k) ∧ ∀ T : Finset (Fin v), T.card = t → ∃ j, T ⊆ B j

/-- The least number of blocks in an ordinary covering design. -/
noncomputable def coveringNumber (v k t : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ B : Fin b → Finset (Fin v), IsCovering B k t}

/-- Row `(v, k, xs)` gives lower bounds on `C(v+i, k+i, 2+i)` at indices `i` of `xs`. -/
def boundTable : List (ℕ × ℕ × List ℕ) :=
  [(29, 7, [23, 87, 300, 960, 2880, 8160, 21970]),
   (34, 7, [31, 136, 544, 2013, 6954, 22601]),
   (35, 7, [32, 144, 592, 2250, 7978, 26594]),
   (34, 8, [24, 94, 339, 1141, 3614, 10842, 30978]),
   (35, 8, [25, 100, 370, 1279, 4157, 12791, 37460]),
   (36, 8, [26, 107, 407, 1443, 4810, 15170, 45510]),
   (47, 8, [43, 230, 1127, 5123, 21773]),
   (49, 8, [45, 250, 1275, 6028, 26624]),
   (40, 9, [26, 107, 409, 1466, 4962, 15950]),
   (41, 9, [27, 114, 446, 1636, 5664, 18611]),
   (47, 9, [35, 168, 749, 3121, 12244, 45478]),
   (54, 9, [45, 248, 1263, 6000, 26770]),
   (61, 9, [56, 348, 1994, 10635, 53175]),
   (36, 10, [18, 61, 194, 582, 1663, 4546, 11934]),
   (46, 10, [27, 116, 464, 1749, 6247, 21240]),
   (53, 10, [36, 177, 812, 3498, 14242]),
   (55, 10, [37, 189, 898, 4007, 16887]),
   (61, 10, [46, 260, 1365, 6720, 31200]),
   (62, 10, [47, 270, 1440, 7200, 33943]),
   (63, 10, [48, 280, 1517, 7702, 36860]),
   (69, 10, [58, 370, 2190, 12130]),
   (70, 10, [59, 381, 2286, 12837]),
   (71, 10, [60, 393, 2391, 13611]),
   (41, 11, [19, 67, 222, 698, 2094, 6021, 16647]),
   (59, 11, [36, 180, 845, 3743, 15721]),
   (60, 11, [37, 189, 902, 4059, 17319]),
   (61, 11, [38, 197, 955, 4366, 18920]),
   (68, 11, [48, 276, 1487, 7542, 36202]),
   (69, 11, [48, 280, 1530, 7869, 38296]),
   (70, 11, [49, 290, 1607, 8380, 41342]),
   (71, 11, [50, 300, 1685, 8907]),
   (80, 11, [62, 419, 2643, 15670]),
   (81, 11, [63, 431, 2752, 16512]),
   (87, 11, [74, 543, 3718, 23902]),
   (88, 11, [75, 557, 3857, 25071]),
   (89, 11, [76, 570, 3990, 26220]),
   (90, 11, [77, 584, 4133, 27455]),
   (45, 12, [19, 68, 229, 733, 2245, 6603, 18709]),
   (65, 12, [37, 188, 900, 4080, 17595]),
   (67, 12, [39, 204, 1006, 4695, 20835]),
   (76, 12, [49, 291, 1622, 8543, 42715]),
   (77, 12, [50, 300, 1693, 9030]),
   (78, 12, [51, 310, 1772, 9569]),
   (86, 12, [62, 415, 2609, 15481]),
   (87, 12, [63, 427, 2715, 16290]),
   (88, 12, [63, 432, 2778, 16854]),
   (89, 12, [64, 444, 2886, 17701]),
   (96, 12, [76, 568, 3976, 26242]),
   (97, 12, [77, 581, 4109]),
   (61, 13, [28, 124, 521, 2084, 7969, 29220]),
   (72, 13, [38, 199, 982, 4604, 20583]),
   (84, 13, [51, 310, 1778, 9668]),
   (85, 13, [51, 314, 1822, 10021]),
   (94, 13, [63, 428, 2740, 16612]),
   (95, 13, [64, 439, 2839, 17389]),
   (96, 13, [64, 444, 2901, 17950]),
   (97, 13, [65, 455, 3003]),
   (65, 14, [28, 124, 520, 2080, 7974, 29378]),
   (79, 14, [39, 208, 1053, 5080, 23425]),
   (90, 14, [50, 304, 1748, 9563]),
   (92, 14, [52, 323, 1898, 10607]),
   (70, 15, [28, 125, 530, 2150, 8374, 31403]),
   (84, 15, [39, 208, 1053, 5090, 23575]),
   (98, 15, [51, 316]),
   (90, 16, [39, 209, 1069, 5233, 24596]),
   (97, 17, [40, 218, 1136]),
   (86, 18, [29, 133, 586, 2484, 10162]),
   (90, 19, [29, 132, 579, 2448, 10005]),
   (91, 19, [29, 134, 594, 2538, 10484]),
   (77, 20, [20, 75, 270, 940, 3173, 10408]),
   (96, 20, [29, 134, 597, 2570]),
   (85, 22, [20, 75, 272, 958]),
   (89, 23, [20, 75, 273]),
   (93, 24, [20, 76]),
   (97, 25, [20])]

/-- General partition lower bound for pair coverings of arbitrary positive multiplicity. -/
def Claim.partitionBound : Prop :=
  ∀ {v k b lam p r d : ℕ} {B : Fin b → Finset (Fin v)},
    IsPairCover B k lam → 2 ≤ p →
    (r - 1) * (k - 1) < lam * (v - 1) →
    r * (k - 1) = lam * (v - 1) + d →
    d < r - lam → d * (d + (k - 1)) < (r - lam) * (r - lam + 1) →
    d + (k - 1) < p * (r - lam + 1) →
    (p + (p - 1) * r) * v ≤ (p + (p - 1) * k) * b

/-- Lower bound for the affine-plane parameter interval (valid for every `q ≥ 2`). -/
def Claim.affineLower : Prop :=
  ∀ {v q s : ℕ}, 2 ≤ q → q + 1 ≤ s → s * q ^ 2 - q + 1 ≤ v →
    q ^ 2 + q ≤ coveringNumber v (s * q) 2

/-- Exact pair covering number `C(v, sq, 2) = q^2 + q` on the affine-plane interval
`sq^2 - q + 1 ≤ v ≤ sq^2` for every prime power `q` and every `s ≥ q + 1`. -/
def Claim.affineExact : Prop :=
  ∀ {v q s : ℕ}, IsPrimePow q → q + 1 ≤ s →
    s * q ^ 2 - q + 1 ≤ v → v ≤ s * q ^ 2 →
    coveringNumber v (s * q) 2 = q ^ 2 + q

/-- At the bottom endpoint with `s = q + 1`, the rounded Horsley Theorem 14(a) expression falls
strictly short for every `q ≥ 2`. -/
def Claim.affineEndpointGap : Prop :=
  ∀ {q : ℕ}, 2 ≤ q →
    ((2 * q + 1) * ((q + 1) * q ^ 2 - q + 1) + (2 * q ^ 2 + q)) / (2 * q ^ 2 + q + 1) <
      coveringNumber ((q + 1) * q ^ 2 - q + 1) ((q + 1) * q) 2

/-- For replication `r = 6m` and block size `2r`, `C(r(2r - 1) + 1, 2r, 2) ≥ r^2 + 3m`. -/
def Claim.doubleReplication : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (6 * m) ^ 2 + 3 * m ≤ coveringNumber (6 * m * (12 * m - 1) + 1) (12 * m) 2

/-- Unbounded `2m`-block improvement over the rounded Horsley Theorem 14(a) expression. -/
def Claim.doubleReplicationGap : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (3 * (6 * m + 1) * (6 * m * (12 * m - 1) + 1) + (6 * (6 * m) + 1)) / (6 * (6 * m) + 2) +
      2 * m ≤ coveringNumber (6 * m * (12 * m - 1) + 1) (12 * m) 2

/-- Table metadata: `75` distinct `(v, k)` rows totaling `355` lifted lower-bound entries. -/
def Claim.tableSize : Prop :=
  boundTable.length = 75 ∧
    (boundTable.map fun r => r.2.2.length).sum = 355 ∧
    (boundTable.map fun r => (r.1, r.2.1)).Nodup

/-- Every entry `xs[i]` of row `(v, k, xs) ∈ boundTable` is a valid lower bound on
`C(v + i, k + i, 2 + i)`. -/
def Claim.tableLower : Prop :=
  ∀ {v k : ℕ} {xs : List ℕ}, (v, k, xs) ∈ boundTable →
    ∀ (i : ℕ) (hi : i < xs.length),
      xs[i] ≤ coveringNumber (v + i) (k + i) (2 + i)

def Claim.coveringNumber_29_7 : Prop :=
  coveringNumber 29 7 2 = 23

def Claim.coveringNumber_34_7 : Prop :=
  coveringNumber 34 7 2 = 31

def Claim.coveringNumber_35_7 : Prop :=
  coveringNumber 35 7 2 = 32

def Claim.coveringNumber_40_9 : Prop :=
  coveringNumber 40 9 2 = 26

def Claim.coveringNumber_41_9 : Prop :=
  coveringNumber 41 9 2 = 27

def Claim.coveringNumber_47_9 : Prop :=
  coveringNumber 47 9 2 = 35

def Claim.coveringNumber_36_10 : Prop :=
  coveringNumber 36 10 2 = 18

def Claim.coveringNumber_41_11 : Prop :=
  coveringNumber 41 11 2 = 19

def Claim.coveringNumber_45_12 : Prop :=
  coveringNumber 45 12 2 = 19

def Claim.coveringNumber_65_14 : Prop :=
  coveringNumber 65 14 2 = 28

def Claim.coveringNumber_70_15 : Prop :=
  coveringNumber 70 15 2 = 28

def Claim.coveringNumber_86_18 : Prop :=
  coveringNumber 86 18 2 = 29

def Claim.coveringNumber_90_19 : Prop :=
  coveringNumber 90 19 2 = 29

def Claim.coveringNumber_77_20 : Prop :=
  coveringNumber 77 20 2 = 20

def Claim.coveringNumber_85_22 : Prop :=
  coveringNumber 85 22 2 = 20

def Claim.coveringNumber_89_23 : Prop :=
  coveringNumber 89 23 2 = 20

def Claim.coveringNumber_93_24 : Prop :=
  coveringNumber 93 24 2 = 20

def Claim.coveringNumber_97_25 : Prop :=
  coveringNumber 97 25 2 = 20

end TruthMines.Results.PairCoveringBounds
