module

public import TruthMines.Core.MeasureTheory.GaugeTheory.FourAxisPlaquetteChessboard
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Results.WilsonSlabOverlap.Joint
public import TruthMines.Results.WilsonSlabOverlap.Plane

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Filter Set Topology

/-- Choose the trial-link radius independently of the plaquette threshold. -/
def chessCost (t r : ℝ) :=
  Real.exp (-(t^2 * (r^2/2 - 192*(1/t)^2))) *
    (((16/(3*Real.pi)) * Real.sqrt (1-(1/t)^2) * (1/t)^3)⁻¹)^4

def radius (η t : ℝ) := Real.sqrt (η/t)

theorem radius_square {η t : ℝ} (hη : 0 < η) (ht : 0 < t) :
    radius η t ^ 2 = η/t := Real.sq_sqrt (by positivity)

theorem chessCost_nonneg (t r : ℝ) : 0 ≤ chessCost t r := by
  unfold chessCost
  positivity

def chessFactor := Real.exp 192 * (((16/(3*Real.pi)) * (1/2))⁻¹)^4

theorem chess_bound {η t : ℝ} (hη : 0 < η) (ht : 2 ≤ t) :
    chessCost t (radius η t) ≤ chessFactor * (t^12 * Real.exp (-(η/2)*t)) := by
  have ht' : 0 < t := by linarith
  have hs : 1/t ≤ 1/2 := by gcongr
  have hs' := pow_le_pow_left₀ (by positivity) hs 2
  have hr : 1/2 ≤ Real.sqrt (1 - (1/t)^2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have he : -(t^2 * ((radius η t)^2/2 - 192*(1/t)^2)) = 192 + -(η/2)*t := by
    rw [radius_square hη ht']
    field_simp
    ring
  rw [chessCost,he,Real.exp_add]
  calc
    _ ≤ Real.exp 192 * Real.exp (-(η/2)*t) *
        (((16/(3*Real.pi)) * (1/2) * (1/t)^3)⁻¹)^4 := by gcongr
    _ = _ := by
      rw [mul_inv, ← inv_pow,inv_div,div_one]
      unfold chessFactor
      ring

theorem chess_small {η v : ℝ} (hη : 0 < η) (hv : 0 < v) :
    ∀ᶠ t in atTop, chessCost t (radius η t) ≤ v := by
  have h : Tendsto (fun t : ℝ => chessFactor * (t^12 * Real.exp (-(η/2)*t))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(12:ℕ)) (η/2)
      (by positivity)).const_mul chessFactor
  filter_upwards [eventually_ge_atTop 2, h.eventually (gt_mem_nhds hv)]
    with t ht ht' using (chess_bound hη ht).trans (le_of_lt ht')

variable {n : ℕ} [NeZero n] {t r q : ℝ}

/-- No separation is needed for actual plaquettes, only distinctness.
The sixth power pays for the possible orientations. -/
theorem chess_faces (heven : Even n) (hn : 4 ≤ n) (ht : 2 ≤ t) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hc : chessCost t r ≤ q^6)
    (P : Finset (Face n)) :
    (law n (t^2)).real {U | ∀ p ∈ P, ¬clear U p r} ≤ q ^ P.card := by
  let k := (P.card+5)/6
  have ht' : 0 < t := by linarith
  have hw := su2_wilsonMeasure_forall_plaquetteDefect_ge_le (box n) (fun _ => heven)
    (fun _ => hn) (sq_nonneg t) (show 0 < 1/t by positivity)
    ((div_lt_one ht').mpr (by linarith)) (r^2/2) P (k:=k) (by unfold k; omega)
  refine (measureReal_mono ?_).trans (hw.trans ?_)
  · intro U hU p hp
    exact le_of_not_ge (mt (clear_iff U p hr).mpr (hU p hp))
  · refine (pow_le_pow_left₀ (chessCost_nonneg t r) hc k).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hq hq' (by unfold k; omega)

end TruthMines.Results.WilsonSlabOverlap
