module

public import TruthMines.Results.NikodymNeighborhoods.Family

/-!
# Uniform vanishing of the linear density of the parameter measure

A parameter ball of radius r imposes an O(r) transverse constraint
on the base points. For a fixed small η, one also has an O(η)
vertical constraint as soon as the ball is sufficiently small.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

lemma area_in_strip {A : Set Plane} (hm : MeasurableSet A) {a b r : ℝ} (hab : a ≤ b)
    (hy : ∀ q ∈ A, q.2 ∈ Icc a b) (l : Plane)
    (hx : ∀ q ∈ A, |q.1 - eval l q.2| ≤ r) :
    volume A ≤ ENNReal.ofReal (2*r*(b-a)) := by
  apply area_by_width hm hab hy
  intro y
  apply le_trans (b := volume (Icc (eval l y-r) (eval l y+r)))
  · apply measure_mono
    intro x h
    have H : |x - eval l y| ≤ r := hx (x,y) h
    rw [abs_le] at H
    constructor <;> linarith
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

namespace Family

variable {z : Plane → ℝ} (F : Family z)

def near (p : Plane) (r : ℝ) : Set Plane :=
  {q | dist (param F.v p) (param F.v q) < r}

lemma measurable_near (p : Plane) (r : ℝ) : MeasurableSet (F.near p r) :=
  measurableSet_lt (measurable_const.dist (param_measurable F.measurable)) measurable_const

lemma mass_le : F.μ univ ≤ 1 := by
  rw [μ,Measure.restrict_apply_univ]
  exact (measure_mono F.sub).trans_eq square_volume

theorem density {η : ℝ} (hη : 0 < η) :
    ∃ d > 0, ∀ p ∈ F.S, ∀ r > 0, r < d →
      F.μ (F.near p r) ≤ ENNReal.ofReal (8*η*r) := by
  obtain ⟨d,hd,H⟩ := F.height η hη
  refine ⟨d,hd,?_⟩
  intro p hp r _ hd'
  rw [μ,Measure.restrict_apply (F.measurable_near p r)]
  apply le_trans (b := ENNReal.ofReal (2*(2*r)*((p.2+η)-(p.2-η))))
  · apply area_in_strip ((F.measurable_near p r).inter F.meas) (by linarith)
      _ (param F.v p)
    · intro q hq
      have h : dist (param F.v p) (param F.v q) < r := hq.1
      have hu : |(param F.v p).1 - (param F.v q).1| < r := abs_fst h
      have hv : |(param F.v p).2 - (param F.v q).2| < r := abs_snd h
      have hs := F.sub hq.2
      have hh := mul_le_mul (show |q.2| ≤ 1 by rw [abs_of_nonneg hs.2.1]; exact hs.2.2)
        hv.le (abs_nonneg _) zero_le_one
      rw [← abs_mul,abs_le] at hh
      rw [abs_lt] at hu
      simp only [eval,param] at hu hh ⊢
      rw [abs_le]
      constructor <;> linarith
    intro q hq
    have hh := abs_le.mp (H p hp q hq.2 (lt_trans hq.1 hd'))
    constructor <;> linarith
  apply le_of_eq
  congr 1
  ring

end Family

end TruthMines.Results.NikodymNeighborhoods
