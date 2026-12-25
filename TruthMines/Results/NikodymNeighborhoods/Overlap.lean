module

public import TruthMines.Results.NikodymNeighborhoods.Tubes

/-!
# A transverse intersection estimate for pairs of horizontal tubes
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

variable {v : Plane → ℝ} {ε δ : ℝ} {p q a b : Plane}

lemma at_intersection (ha : a ∈ tube v ε δ p ∩ tube v ε δ q) :
    |((param v p).1 - (param v q).1) + a.2 * ((param v p).2 - (param v q).2)| ≤ 2*δ := by
  have H := abs_lt.mp ha.1.2
  have K := abs_lt.mp ha.2.2
  unfold eval at H K
  rw [abs_le]
  constructor <;> linarith

lemma slope_gap (hp : p ∈ square) (he : 0 < ε) (hd : 0 < δ)
    (ha : a ∈ tube v ε δ p ∩ tube v ε δ q)
    (hr : 8*δ ≤ dist (param v p) (param v q)) :
    dist (param v p) (param v q) ≤ 4 * |(param v p).2 - (param v q).2| := by
  have hy : |a.2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [ha.1.1.1,ha.1.1.2,hp.2.1,hp.2.2]
  have H := abs_le.mp (at_intersection ha)
  have K := mul_le_mul_of_nonneg_right hy (abs_nonneg ((param v p).2-(param v q).2))
  rw [← abs_mul, abs_le] at K
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hr ⊢
  have hu : |(param v p).1 - (param v q).1| ≤
      2*δ + 2 * |(param v p).2 - (param v q).2| := by
    rw [abs_le]
    constructor <;> linarith only [H,K]
  have h0 := abs_nonneg ((param v p).2 - (param v q).2)
  apply max_le
  · rcases le_max_iff.mp hr with h|h <;> linarith
  linarith

lemma separation (hp : p ∈ square) (he : 0 < ε) (hd : 0 < δ)
    (ha : a ∈ tube v ε δ p ∩ tube v ε δ q)
    (hb : b ∈ tube v ε δ p ∩ tube v ε δ q)
    (hr : 8*δ ≤ dist (param v p) (param v q)) :
    |b.2-a.2| ≤ 16*δ / dist (param v p) (param v q) := by
  have hr' : 0 < dist (param v p) (param v q) := by linarith
  rw [le_div_iff₀ hr']
  apply (mul_le_mul_of_nonneg_left (slope_gap hp he hd ha hr) (abs_nonneg _)).trans
  rw [mul_left_comm,← abs_mul]
  have H : |(b.2 - a.2) * ((param v p).2 - (param v q).2)| ≤ 4*δ := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (at_intersection ha), abs_le.mp (at_intersection hb)]
  linarith

theorem transverse (hp : p ∈ square) (he : 0 < ε) (hd : 0 < δ)
    (hr : 8*δ ≤ dist (param v p) (param v q)) :
    volume (tube v ε δ p ∩ tube v ε δ q) ≤
      ENNReal.ofReal (64*δ^2/dist (param v p) (param v q)) := by
  by_cases hn : (tube v ε δ p ∩ tube v ε δ q).Nonempty
  · obtain ⟨a,ha⟩ := hn
    let d := 16*δ/dist (param v p) (param v q)
    have h0 : 0 ≤ d := by unfold d; positivity
    apply le_trans (b := ENNReal.ofReal (2*δ*((a.2+d)-(a.2-d))))
    · refine area_in_strip ((tube_measurable ..).inter (tube_measurable ..)) (by linarith)
        ?_ (param v p) (fun _ hb => hb.1.2.le)
      intro b hb
      have h : |b.2-a.2| ≤ d := separation hp he hd ha hb hr
      rw [abs_le] at h
      constructor <;> linarith
    apply le_of_eq
    congr 1
    unfold d
    ring
  simp [not_nonempty_iff_eq_empty.mp hn]

lemma crude (v : Plane → ℝ) (p q : Plane) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ) :
    volume (tube v ε δ p ∩ tube v ε δ q) ≤ ENNReal.ofReal (2*δ) := by
  apply (measure_mono inter_subset_left).trans
  rw [tube_area v p he']
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_right (by positivity) (by linarith)

theorem overlap {r : ℝ} (hp : p ∈ square) (he : 0 < ε) (he' : ε ≤ 1) (hd : 0 < δ)
    (h0 : 0 < r) (hr : r ≤ dist (param v p) (param v q)) :
    volume (tube v ε δ p ∩ tube v ε δ q) ≤ ENNReal.ofReal (64*δ^2/r) := by
  by_cases h : 8*δ ≤ dist (param v p) (param v q)
  · exact (transverse hp he hd h).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (by positivity) h0 hr))
  apply (crude v p q he he' hd).trans
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ h0]
  have h' : r ≤ 8*δ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h' hd.le]

end TruthMines.Results.NikodymNeighborhoods
