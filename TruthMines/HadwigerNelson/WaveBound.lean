import TruthMines.HadwigerNelson.SectorCertificate
import TruthMines.HadwigerNelson.StarCriterion

/-!
# A six-colouring bound for finite sets of unit segments
-/

open Real

namespace TruthMines.HadwigerNelson

namespace Grid.Witness

def width : ℕ := 1847500000000
def length : ℕ := 12900000000

/-- Two polynomial pieces used only to propose the cut at a grid point. -/
def cut (a : ℕ) : ℕ :=
  let v := threeEighths - a
  if a ≤ 257227000000 then 956984310000 + down v 111225800000
  else
    let f := 7393260000 + down v (1196980760000 + down v 1456323960000)
    923749510000 + down v (413271520000 - down v f)

/-- Choose both parts of the band from a common target angular length.
The threshold controls the amount of overlap spent on the comparison. -/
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

def blocks : List Plan.Block := .singles 236 :: List.replicate 11 (.pairs 12)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem certified : (plan 2167050000).accepts blocks 23114630000 = true := by
  decide +kernel

theorem sector_bound (S : Finset ℝ) :
    sector S (739 / 400) ≤ S.card * (2311463 / 800000000000) := by
  have h := (plan 2167050000).sector_le S certified
  change sector S (val 1847500000000) ≤ S.card * (val 250000000 * val 23114630000 / 2) at h
  norm_num [val, scale] at h ⊢
  exact h

end Grid.Witness

/-- Every family of at most 251100 unit segments in the real Euclidean plane
admits a six-colouring separating the endpoints of every segment. -/
theorem six_colours_of_card_le {E : Finset (Plane × Plane)}
    (hE : ∀ e ∈ E, dist e.1 e.2 = 1) (hsize : E.card ≤ 251100) :
    ∃ c : Plane → Fin 6, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  apply six_of_sector hE (by norm_num) (by norm_num) (by norm_num) Grid.Witness.sector_bound
  have h : (E.card : ℝ) ≤ 251100 := by exact_mod_cast hsize
  linarith [Real.pi_gt_d20]

end TruthMines.HadwigerNelson
