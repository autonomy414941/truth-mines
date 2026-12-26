module

public import TruthMines.Results.WilsonSlabOverlap.ColumnFaces
public import TruthMines.Results.WilsonSlabOverlap.ColumnTests
public import TruthMines.Results.WilsonSlabOverlap.ScoreDifference
public import TruthMines.Results.WilsonSlabOverlap.SignalBound

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion
variable {n N : ℕ} [NeZero n] {o : Plane} {z : Site n} {U W : Field n} {t K r : ℝ}

def readings (o : Plane) (z : Site n) (N : ℕ) (U : Field n) (v : Position) :=
  scored (top o z v) (frame o z v N U) U

def observedRows (o : Plane) (z : Site n) (N : ℕ) (U : Field n) : Rows (Tests N) :=
  let Y := readings o z N U
  Y (true,false) + Y (true,true) - (Y (false,false) + Y (false,true))

theorem observedRows_get (o : Plane) (z : Site n) (U : Field n) (i : Tests N) :
    observedRows o z N U i =
      contrast U (sample o z i) o.a o.c (line U (shiftSite z 0) o.d (height i)) := by
  rw [contrast,rot_sub,arm,arm,rot_add,rot_add,← rot_mul,← rot_mul]
  rfl

theorem quiet_observed (h : ∀ v, U ∉ noisy o N t K v z) :
    Quiet t (64*K) (probe o z N U) (observedRows o z N U) := by
  have hh (v) : Quiet t (16*K) (probe o z N U) (readings o z N U v) :=
    quiet_of_not_loud (h v)
  rw [show 64*K = 16*K+16*K+(16*K+16*K) by ring]
  exact ((hh _).add (hh _)).sub ((hh _).add (hh _))

def relativeLink (z : Site n) (U W : Field n) :=
  delta (timeLink U z) (timeLink (refresh U W) z)

def rowError (N : ℕ) (r : ℝ) := (12 + 24*(N : ℝ))*r^2

theorem observed_error (hn : 2 ≤ n) (hz : z 0 = 0)
    (h : U ∉ spoiled o N r z) (h' : refresh U W ∉ spoiled o N r z) (i : Tests N) :
    ‖((observedRows o z N U - observedRows o z N (refresh U W)) -
      signals (probe o z N U) (relativeLink z U W)) i‖ ≤ rowError N r := by
  let k := height i
  have hk := height_le i
  have hx : reach z o.d k 0 = 0 := (reach_other _ o.hd.ne' k).trans hz
  have hl := clean_line h' hk
  rw [line_refresh _ _ _ o.hd,line_refresh _ _ _ o.hd] at hl
  have hb := transported_contrast hn U W o.ha o.hc z _ hx _ _
    (clean_cell h hk) (clean_cell h' hk) (clean_line h hk) hl
  simp only [PiLp.sub_apply,observedRows_get,signal_get,line_refresh _ _ _ o.hd]
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hi : (height i : ℝ) ≤ 6*(N : ℝ) := by exact_mod_cast hk
  linarith

theorem relative_ceiling (hn : 2 ≤ n) (hz : z 0 = 0)
    (h : U ∉ spoiled o N r z) (h' : refresh U W ∉ spoiled o N r z)
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hy : ∀ v, U ∉ noisy o N t K v z)
    (hy' : ∀ v, refresh U W ∉ noisy o N t K v z)
    (hm : t * (Fintype.card (Tests N) * rowError N r) ≤ 1) :
    t^2 * ‖signals (probe o z N U) (relativeLink z U W)‖^2 ≤ (128*K+1)^2 := by
  have hq := quiet_observed hy'
  rw [probe_refresh] at hq
  exact signal_bound ht hK _ (quiet_observed hy) hq
    (by unfold rowError; positivity) (observed_error hn hz h h') hm

end TruthMines.Results.WilsonSlabOverlap
