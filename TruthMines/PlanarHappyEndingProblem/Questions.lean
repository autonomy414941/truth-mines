import TruthMines.Frontier
import TruthMines.PlanarHappyEndingProblem.OverlappingShiftResidualBounds
import TruthMines.PlanarHappyEndingProblem.HereditaryNonagonBound
import TruthMines.PlanarHappyEndingProblem.HereditaryDecagonBound
import TruthMines.PlanarHappyEndingProblem.ShiftedLWalkCompression
import TruthMines.PlanarHappyEndingProblem.HendecagonES11UpperBound

/-!
# Named Questions and Frontier for the Planar Happy Ending Problem

This module registers our unconditional pure-kernel upper-bound advances on the planar
Erdős–Szekeres convex polygon problem ("Happy Ending Problem", OEIS A001197) alongside the
sharpest remaining open frontier conjectures:

* **Hereditary cyclic Ferrers + `4`-cap block dual LP records (`n = 9, 10, 11`)**:
  - `NonagonErdosSzekeresUpperBound1278` (`erdos_szekeres_9_le_1278`): proves **`ES(9) ≤ 1278`**
    (`C_9 ≤ 787`, `D_9 ≤ 489`) via pure-kernel integer-weighted dual LP certificates over
    hereditary convex Ferrers cycles and horizontal `4`-cap block threshold maps, improving
    Nassajian Mojarrad & Vlachos (*Discrete Comput. Geom.* 56 (2016), 165–180, Theorem 1.1;
    Aichholzer et al., `arXiv:2603.05339`, March 2026, Lemma 10, p. 13: `1508`) by **`230` points**
    and sharpening `NonagonErdosSzekeresUpperBound1384` (`1384`) by a further **`106` points**.
  - `DecagonErdosSzekeresUpperBound5144` (`erdos_szekeres_10_le_5144`): proves **`ES(10) ≤ 5144`**
    (`C_10 ≤ 3200`, `D_10 ≤ 1942`) via pure-kernel integer-weighted dual LP certificates over
    hereditary convex Ferrers cycles and horizontal `4`-cap block threshold maps, improving
    Nassajian Mojarrad & Vlachos (2016, Theorem 1.1: `5645`) by **`501` points** and sharpening
    `DecagonErdosSzekeresUpperBound5325` (`5325`) by a further **`181` points**.
  - `HendecagonErdosSzekeresUpperBound19992` (`erdos_szekeres_11_le_19992`): proves
    **`ES(11) ≤ 19992`** (`< 20000`) via a `3558`-cycle balanced `Trie4` dual-LP certificate
    (`C_11 ≤ 11868`) and a joint `733`-cycle + `191`-block residual `Trie4` dual-LP certificate
    (`D_11 ≤ 8122`), improving Nassajian Mojarrad & Vlachos (2016, Theorem 1.1: `21309`) by
    **`1317` points** and sharpening `HendecagonErdosSzekeresUpperBound20409` (`20409`) by a further
    **`417` points**.
* **All-`n` shifted L-walk hereditary cyclic + overlapping `4`-cap shift upper bound (`n ≥ 9`)**:
  - `ShiftedLWalkGeneralErdosSzekeresUpperBound`
    (`erdos_szekeres_lwalk_overlapping_upper_bound`): proves for every `n ≥ 9` that
    `ES(n) ≤ C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - ((n - 2) * C(2n - 10, n - 2) + C(n - 6, 2) - 1) / C(n - 6, 2) - ((2n - 10).choose (n - 3) + (n - 7)) / (n - 6)`,
    subtracting an additional `⌈C(2n - 10, n - 3) / (n - 6)⌉ = Θ(4^n / n^(3/2))` from
    `OverlappingShiftGeneralErdosSzekeresUpperBound` for every integer `n ≥ 9` and establishing
    **`ES(14) ≤ 1172186`** (`-2356` below `1174542`, `-11934` below `1184120`),
    **`ES(15) ≤ 4511665`** (`-13997` below `4525662`, `-41991` below `4553656`), and
    **`ES(16) ≤ 17412932`** (`-49742` below `17462674`, `-149226` below `17562158`).
* **Direct projective `4`-cap block-compression records (`12 ≤ n ≤ 13`, plus retained `9 ≤ n ≤ 14`)**:
  - `DodecagonErdosSzekeresUpperBound78561` (`erdos_szekeres_12_le_78561`) and
    `TridecagonErdosSzekeresUpperBound303296` (`erdos_szekeres_13_le_303296`): certified via the
    three-interval threshold bijection and subset-mask quotient reduction on projective shift blocks
    (`verifyMaskShift_sound`), proving **`ES(12) ≤ 78561`** (`-2379` below `80940`) and
    **`ES(13) ≤ 303296`** (`-5664` below `308960`), alongside retained `ES(9) ≤ 1384`,
    `ES(10) ≤ 5325`, `ES(11) ≤ 20409`, and `ES(14) ≤ 1174542`.
* **Open frontier questions**:
  - `PlanarHappyEndingHeptagonConjecture` (`ES(7) = 33`),
  - `ErdosSzekeresConvexPolygonConjecture` (`ES(k) = 2^(k - 2) + 1` for all `k ≥ 3`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PlanarHappyEndingProblem

/-! ## Settled explicit Erdős–Szekeres upper-bound advances -/

/-- **Hereditary-Cycle Sharpened Explicit Nonagon Upper Bound (`ES(9) ≤ 1278`)**:
every general-position set of `1278` points in `ℝ²` contains `9` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `1508` by `230` points and `1384` by `106`
points). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(9) <= 1278" "OEIS A001197" "Mojarrad Vlachos 1508"]
def NonagonErdosSzekeresUpperBound1278 : Prop :=
  ErdosSzekeresForcing 9 1278

theorem nonagonErdosSzekeresUpperBound1278_proved :
    NonagonErdosSzekeresUpperBound1278 :=
  erdos_szekeres_9_le_1278

/-- **Hereditary-Cycle Sharpened Explicit Decagon Upper Bound (`ES(10) ≤ 5144`)**:
every general-position set of `5144` points in `ℝ²` contains `10` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `5645` by `501` points and `5325` by `181`
points). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(10) <= 5144" "OEIS A001197" "Mojarrad Vlachos 5645"]
def DecagonErdosSzekeresUpperBound5144 : Prop :=
  ErdosSzekeresForcing 10 5144

theorem decagonErdosSzekeresUpperBound5144_proved :
    DecagonErdosSzekeresUpperBound5144 :=
  erdos_szekeres_10_le_5144

/-- **Hereditary-Cycle Sharpened Explicit Hendecagon Upper Bound (`ES(11) ≤ 19992`)**:
every general-position set of `19992` points in `ℝ²` contains `11` points in convex position
(breaking the `20000` threshold: improving Nassajian Mojarrad & Vlachos 2016's `21309` by `1317`
points and `20409` by `417` points). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(11) <= 19992" "OEIS A001197" "Mojarrad Vlachos 21309"]
def HendecagonErdosSzekeresUpperBound19992 : Prop :=
  ErdosSzekeresForcing 11 19992

theorem hendecagonErdosSzekeresUpperBound19992_proved :
    HendecagonErdosSzekeresUpperBound19992 :=
  erdos_szekeres_11_le_19992

/-- **Direct-Projective Nonagon Upper Bound (`ES(9) ≤ 1384`)** (retained catalog entry; sharpened
further to `1278` by `NonagonErdosSzekeresUpperBound1278`). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(9) <= 1384" "OEIS A001197" "Mojarrad Vlachos 1508"]
def NonagonErdosSzekeresUpperBound1384 : Prop :=
  ErdosSzekeresForcing 9 1384

theorem nonagonErdosSzekeresUpperBound1384_proved :
    NonagonErdosSzekeresUpperBound1384 :=
  erdos_szekeres_9_le_1384

/-- **Direct-Projective Decagon Upper Bound (`ES(10) ≤ 5325`)** (retained catalog entry; sharpened
further to `5144` by `DecagonErdosSzekeresUpperBound5144`). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(10) <= 5325" "OEIS A001197" "Mojarrad Vlachos 5645"]
def DecagonErdosSzekeresUpperBound5325 : Prop :=
  ErdosSzekeresForcing 10 5325

theorem decagonErdosSzekeresUpperBound5325_proved :
    DecagonErdosSzekeresUpperBound5325 :=
  erdos_szekeres_10_le_5325

/-- **Explicit 11-Gon Upper Bound (`ES(11) ≤ 20409`)** (retained catalog entry; sharpened further
to `19992` by `HendecagonErdosSzekeresUpperBound19992`). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(11) <= 20409" "OEIS A001197"]
def HendecagonErdosSzekeresUpperBound20409 : Prop :=
  ErdosSzekeresForcing 11 20409

theorem hendecagonErdosSzekeresUpperBound20409_proved :
    HendecagonErdosSzekeresUpperBound20409 :=
  erdos_szekeres_11_le_20409

/-- **Explicit 12-Gon Upper Bound (`ES(12) ≤ 78561`)**:
every general-position set of `78561` points in `ℝ²` contains `12` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `80940` by `2379` points and `80830` by `2269`
points). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(12) <= 78561" "OEIS A001197"]
def DodecagonErdosSzekeresUpperBound78561 : Prop :=
  ErdosSzekeresForcing 12 78561

theorem dodecagonErdosSzekeresUpperBound78561_proved :
    DodecagonErdosSzekeresUpperBound78561 :=
  erdos_szekeres_12_le_78561

/-- **Explicit 13-Gon Upper Bound (`ES(13) ≤ 303296`)**:
every general-position set of `303296` points in `ℝ²` contains `13` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `308960` by `5664` points and `308102` by `4806`
points). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(13) <= 303296" "OEIS A001197"]
def TridecagonErdosSzekeresUpperBound303296 : Prop :=
  ErdosSzekeresForcing 13 303296

theorem tridecagonErdosSzekeresUpperBound303296_proved :
    TridecagonErdosSzekeresUpperBound303296 :=
  erdos_szekeres_13_le_303296

/-- **Sharpened Explicit 14-Gon Upper Bound (`ES(14) ≤ 1172186`)**:
every general-position set of `1172186` points in `ℝ²` contains `14` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `1184120` by `11934` points and `1174542` by `2356`
points). -/
theorem erdos_szekeres_14_le_1172186 : ErdosSzekeresForcing 14 1172186 := by
  have h := erdos_szekeres_lwalk_overlapping_upper_bound (n := 14) (by decide)
  have hVal : (2 * 14 - 5).choose (14 - 2) - (2 * 14 - 8).choose (14 - 3) + 2 -
      ((14 - 2) * (2 * 14 - 10).choose (14 - 2) + (14 - 6).choose 2 - 1) / (14 - 6).choose 2 -
      ((2 * 14 - 10).choose (14 - 3) + (14 - 7)) / (14 - 6) = 1172186 := by decide
  rwa [hVal] at h

@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(14) <= 1172186" "OEIS A001197"]
def TetradecagonErdosSzekeresUpperBound1172186 : Prop :=
  ErdosSzekeresForcing 14 1172186

theorem tetradecagonErdosSzekeresUpperBound1172186_proved :
    TetradecagonErdosSzekeresUpperBound1172186 :=
  erdos_szekeres_14_le_1172186

/-- **Explicit 14-Gon Upper Bound (`ES(14) ≤ 1174542`)** (retained catalog entry; sharpened further
to `1172186` by `TetradecagonErdosSzekeresUpperBound1172186`). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(14) <= 1174542" "OEIS A001197"]
def TetradecagonErdosSzekeresUpperBound1174542 : Prop :=
  ErdosSzekeresForcing 14 1174542

theorem tetradecagonErdosSzekeresUpperBound1174542_proved :
    TetradecagonErdosSzekeresUpperBound1174542 :=
  erdos_szekeres_14_le_1174542

/-- **Explicit 15-Gon Upper Bound (`ES(15) ≤ 4511665`)**:
every general-position set of `4511665` points in `ℝ²` contains `15` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `4553656` by `41991` points and `4525662` by
`13997` points). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(15) <= 4511665" "OEIS A001197"]
def PentadecagonErdosSzekeresUpperBound4511665 : Prop :=
  ErdosSzekeresForcing 15 4511665

theorem pentadecagonErdosSzekeresUpperBound4511665_proved :
    PentadecagonErdosSzekeresUpperBound4511665 :=
  erdos_szekeres_15_le_4511665

/-- **Explicit 16-Gon Upper Bound (`ES(16) ≤ 17412932`)**:
every general-position set of `17412932` points in `ℝ²` contains `16` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `17562158` by `149226` points and `17462674` by
`49742` points). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(16) <= 17412932" "OEIS A001197"]
def HexadecagonErdosSzekeresUpperBound17412932 : Prop :=
  ErdosSzekeresForcing 16 17412932

theorem hexadecagonErdosSzekeresUpperBound17412932_proved :
    HexadecagonErdosSzekeresUpperBound17412932 :=
  erdos_szekeres_16_le_17412932

/-- **Shifted L-Walk + Overlapping Shift-Block General Erdős–Szekeres Upper Bound (`n ≥ 9`)**:
for every `n ≥ 9`, every general-position planar point set of size
`C(2n - 5, n - 2) - C(2n - 8, n - 3) + 2 - ((n - 2) * C(2n - 10, n - 2) + C(n - 6, 2) - 1) / C(n - 6, 2) - ((2n - 10).choose (n - 3) + (n - 7)) / (n - 6)`
contains `n` points in convex position, strictly improving
`OverlappingShiftGeneralErdosSzekeresUpperBound` for every integer `n ≥ 9` by simultaneously
compressing `C_n` via shifted L-walk hereditary convex cycles and `D_n` via overlapping `4`-cap
shift blocks. -/
@[open_question, search_keys "Erdos-Szekeres upper bound" "shifted L-walk hereditary cycles" "Mojarrad Vlachos 2016" "OEIS A001197"]
def ShiftedLWalkGeneralErdosSzekeresUpperBound : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 2) * (2 * n - 10).choose (n - 2) + (n - 6).choose 2 - 1) / (n - 6).choose 2 -
        ((2 * n - 10).choose (n - 3) + (n - 7)) / (n - 6))

theorem shiftedLWalkGeneralErdosSzekeresUpperBound_proved :
    ShiftedLWalkGeneralErdosSzekeresUpperBound :=
  fun _ hn => erdos_szekeres_lwalk_overlapping_upper_bound hn

/-- **Overlapping Shift-Block General Erdős–Szekeres Upper Bound (`n ≥ 8`)** (retained catalog
entry; sharpened for all `n ≥ 9` by `ShiftedLWalkGeneralErdosSzekeresUpperBound`). -/
@[open_question, search_keys "Erdos-Szekeres upper bound" "overlapping shift blocks" "Mojarrad Vlachos 2016" "OEIS A001197"]
def OverlappingShiftGeneralErdosSzekeresUpperBound : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 2) * (2 * n - 10).choose (n - 2) + (n - 6).choose 2 - 1) / (n - 6).choose 2)

theorem overlappingShiftGeneralErdosSzekeresUpperBound_proved :
    OverlappingShiftGeneralErdosSzekeresUpperBound :=
  fun _ hn => erdos_szekeres_overlapping_shift_upper_bound hn

/-- **Explicit Nonagon Upper Bound (`ES(9) ≤ 1443`)** (retained catalog entry; sharpened further to
`1278` by `NonagonErdosSzekeresUpperBound1278`). -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(9)" "OEIS A001197" "Mojarrad Vlachos 1508"]
def NonagonErdosSzekeresUpperBound1443 : Prop :=
  ErdosSzekeresForcing 9 1443

theorem nonagonErdosSzekeresUpperBound1443_proved :
    NonagonErdosSzekeresUpperBound1443 :=
  erdos_szekeres_9_le_1443

/-- **2D Antitone Block-Compressed General Erdős–Szekeres Upper Bound (`n ≥ 7`)** (retained catalog
entry; sharpened for all `n ≥ 9` by `ShiftedLWalkGeneralErdosSzekeresUpperBound`). -/
@[open_question, search_keys "Erdos-Szekeres upper bound" "Mojarrad Vlachos 2016" "Happy Ending Problem" "OEIS A001197"]
def BlockCompressed2DGeneralErdosSzekeresUpperBound : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    ErdosSzekeresForcing n
      ((2 * n - 5).choose (n - 2) - (2 * n - 8).choose (n - 3) + 2 -
        ((n - 7) / 3 + (n - 2)).choose (n - 2) * (n - 2))

theorem blockCompressed2DGeneralErdosSzekeresUpperBound_proved :
    BlockCompressed2DGeneralErdosSzekeresUpperBound :=
  fun _ hn => erdos_szekeres_2d_block_compressed_upper_bound hn

/-! ## Open frontier questions -/

/-- **Planar Happy Ending Heptagon Conjecture (`ES(7) = 33`)**:
every general-position set of `33` points in `ℝ²` contains `7` points in convex position. -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "ES(7)" "33" "convex heptagon" "planar"]
def PlanarHappyEndingHeptagonConjecture : Prop :=
  ErdosSzekeresForcing 7 33

/-- **Full Erdős–Szekeres Convex Polygon Conjecture (`ES(k) = 2^(k - 2) + 1`)**:
for every `k ≥ 3`, every general-position set of `2^(k - 2) + 1` points in `ℝ²` contains
`k` points in convex position. -/
@[open_question, search_keys "Erdos-Szekeres" "Happy Ending" "2^(k-2)+1" "convex polygon" "planar"]
def ErdosSzekeresConvexPolygonConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → ErdosSzekeresForcing k (2 ^ (k - 2) + 1)

end TruthMines.PlanarHappyEndingProblem
