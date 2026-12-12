import TruthMines.HadwigerNelson.SectorCertificate
import TruthMines.HadwigerNelson.AnchorCertificate
import TruthMines.HadwigerNelson.TwoEndpoints

/-!
# A six-colouring bound for finite sets of unit segments

These rational proposals are independently checked in the kernel.
For the estimate centred on the two-choice strip, use a comparison
between rows 21 mesh steps apart. At the opposite endpoints, use
three families of increasing angular windows. Both estimates refer to
the same overlap function at length 0.02268 radians.
-/

open Real

namespace TruthMines.HadwigerNelson

namespace Grid.Witness

def width : ℕ := 1847500000000
def length : ℕ := 22680000000

/-- Polynomial pieces proposing the cut at each mesh point. -/
def cut (a : ℕ) : ℕ :=
  let v := threeEighths - a
  if a = threeEighths then width / 2
  else if a ≤ 257226996249 then 956984314931 + down v 111225799128
  else
    let h := 7393259359 + down v (1196980764151 + down v 1456323963595)
    923749513629 + down v (413271523683 - down v h)

def mesh : Mesh := ⟨width, 250000000, 500, cut⟩

/-- Left and right mesh indices on the full half-unit row. -/
def offers : Portfolio where
  low := [⟨1025, 1036⟩, ⟨1023, 1040⟩, ⟨1021, 1043⟩, ⟨1019, 1047⟩, ⟨1017, 1050⟩,
    ⟨1015, 1054⟩, ⟨1012, 1059⟩, ⟨1008, 1066⟩, ⟨1005, 1071⟩, ⟨1003, 1075⟩,
    ⟨1000, 1080⟩, ⟨999, 1085⟩, ⟨997, 1093⟩, ⟨996, 1098⟩, ⟨994, 1107⟩,
    ⟨992, 1115⟩, ⟨991, 1120⟩, ⟨989, 1129⟩, ⟨987, 1138⟩, ⟨985, 1147⟩,
    ⟨983, 1156⟩, ⟨981, 1165⟩, ⟨977, 1183⟩]
  high := [⟨1988, 1999⟩, ⟨1984, 1999⟩, ⟨1980, 1999⟩, ⟨1976, 1999⟩, ⟨1972, 1999⟩,
    ⟨1967, 1999⟩, ⟨1959, 1999⟩, ⟨1951, 1999⟩, ⟨1943, 1999⟩, ⟨1935, 1999⟩,
    ⟨1927, 1999⟩, ⟨1919, 1999⟩, ⟨1911, 1999⟩, ⟨1903, 1999⟩, ⟨1895, 1999⟩,
    ⟨1887, 1999⟩, ⟨1879, 1999⟩, ⟨1871, 1999⟩, ⟨1863, 1999⟩, ⟨1847, 1999⟩,
    ⟨1831, 1999⟩]
  across := [⟨1512, 1541⟩, ⟨1496, 1557⟩, ⟨1480, 1572⟩, ⟨1466, 1585⟩, ⟨1458, 1593⟩,
    ⟨1447, 1603⟩, ⟨1430, 1618⟩, ⟨1421, 1626⟩, ⟨1412, 1634⟩, ⟨1404, 1641⟩,
    ⟨1390, 1653⟩, ⟨1381, 1660⟩, ⟨1373, 1667⟩, ⟨1360, 1678⟩, ⟨1351, 1685⟩,
    ⟨1340, 1694⟩, ⟨1331, 1701⟩, ⟨1317, 1712⟩, ⟨1308, 1719⟩, ⟨1297, 1727⟩,
    ⟨1281, 1739⟩, ⟨1266, 1750⟩, ⟨1250, 1762⟩]

/-- The threshold determines the extent of the comparison band. -/
def band (p q r s : Profile) (target threshold : ℕ) : Comparison :=
  let margin := min r.inward s.inward
  let k := max p.inwardHi q.inwardHi
  let slope := quotient scale (chordHi (min (min r.x r.y) (min s.x s.y)))
  let t := min (min p.a p.b) (min q.a q.b)
  let rise := ceiling scale t
  let head := max target (ceiling k t)
  let kink := down head t - k
  let excess := down margin slope + length - 2 * head - threshold
  let u := min kink (quotient excess slope)
  let v := quotient (excess - down kink slope) (slope + 2 * rise)
  let size := min (margin - 1) (u + v)
  ⟨size, min size kink, margin, slope, head, rise⟩

def bands (threshold : ℕ) (p q : Profile) (h : ℕ) : Pair :=
  let r := p.flip width
  let s := q.flip width
  let target := max (gapHi p q width h) (length - gapLo p q width h)
  ⟨band p q r s target threshold, band r s p q target threshold⟩

def plan (threshold : ℕ) : Plan :=
  ⟨width, 250000000, length, cut, bands threshold⟩

def blocks : List Plan.Block := .singles 248 :: List.replicate 6 (.pairs 21)

def comparison := plan 1946000000
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem certified : comparison.accepts blocks 20839787276 295045910264 = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem anchors : offers.certifies mesh length 23688225990 109244191 = true := by
  decide +kernel

theorem sector_bound (S : Finset ℝ) :
    sector S (val 1847500000000) ≤ S.card * (val 250000000 * val 20839787276 / 2) +
      val 250000000 * val 295045910264 * overlap S (val 22680000000) :=
  comparison.sector_le S certified

theorem anchor_bound :
    ∃ W : Wave, W.w = val 1847500000000 ∧ ∀ S : Finset ℝ,
      W.anchor S ≤ 2 * (S.card * (val 250000000 * val 23688225990 / 2) -
        val 109244191 * overlap S (val 22680000000)) :=
  Portfolio.sound anchors

end Grid.Witness

/-- Every family of at most 263950 unit segments in the real Euclidean plane
admits a six-colouring separating the endpoints of every segment. -/
theorem six_colours_of_card_le {E : Finset (Plane × Plane)}
    (hE : ∀ e ∈ E, dist e.1 e.2 = 1) (hsize : E.card ≤ 263950) :
    ∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  refine six_with_credit (α := 169/250) hE (Grid.val_nonneg _) ?_ ?_ (by norm_num)
    Grid.Witness.sector_bound Grid.Witness.anchor_bound ?_ ?_ ?_
  all_goals norm_num [Grid.val, Grid.scale]
  have h : (E.card : ℝ) ≤ 263950 := by exact_mod_cast hsize
  linarith [Real.pi_gt_d20]

end TruthMines.HadwigerNelson
