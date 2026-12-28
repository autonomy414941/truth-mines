module

public import TruthMines.Results.FiveBody.InternalSystem

/-!
# Size and gap estimates throughout the region of a visit
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real

def Masses.extent (m : Masses) :=
  max (√(4/m.pair.μ)) (√(4/m.triple.μ))

lemma Masses.extent_pos (m : Masses) : 0 < m.extent :=
  lt_max_of_lt_left (Real.sqrt_pos.mpr (div_pos (by norm_num) m.pair.μ_pos))

namespace System

variable {X : System} {m : Masses} {t : ℝ}

lemma sizeSq_nonneg (X : System) (m : Masses) (t : ℝ) : 0 ≤ X.sizeSq m t :=
  add_nonneg (mul_nonneg m.pair.μ_pos.le (sq_nonneg _))
    (mul_nonneg m.triple.μ_pos.le (sq_nonneg _))

lemma square_size (X : System) (m : Masses) (t : ℝ) : (X.size m t)^2 = X.sizeSq m t :=
  Real.sq_sqrt (X.sizeSq_nonneg m t)

lemma size_pos (hx : X.x.q t ≠ 0) : 0 < X.size m t :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
    (mul_pos m.pair.μ_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)))
    (mul_nonneg m.triple.μ_pos.le (sq_nonneg _)))

lemma size_bound (hs : X.size m t ≤ 2) : X.sizeSq m t ≤ 4 := by
  rw [← square_size]
  nlinarith [show 0 ≤ X.size m t from Real.sqrt_nonneg _]

lemma extent_bound (hs : X.size m t ≤ 2) :
    ‖X.x.q t‖ ≤ m.extent ∧ ‖(X.y m).q t‖ ≤ m.extent := by
  have he := size_bound hs
  unfold sizeSq at he
  constructor
  · exact (Real.le_sqrt_of_sq_le ((le_div_iff₀' m.pair.μ_pos).mpr
      ((le_add_of_nonneg_right (mul_nonneg m.triple.μ_pos.le (sq_nonneg _))).trans he))).trans
      (le_max_left _ _)
  · exact (Real.le_sqrt_of_sq_le ((le_div_iff₀' m.triple.μ_pos).mpr
      ((le_add_of_nonneg_left (mul_nonneg m.pair.μ_pos.le (sq_nonneg _))).trans he))).trans
      (le_max_right _ _)

lemma pair_dist (p : PairMass) (x y : Space) :
    ‖x - p.center x y‖ ≤ ‖y-x‖ ∧ ‖y - p.center x y‖ ≤ ‖y-x‖ := by
  constructor
  · rw [norm_sub_rev,PairMass.center,add_sub_cancel_left]
    exact p.left_norm _
  · rw [norm_sub_rev,p.right_center,add_sub_cancel_left]
    exact p.right_norm _

lemma cluster_extent (hs : X.size m t ≤ 2) (i : Fin 3) :
    ‖X.internal t i - (X.cluster m).q t‖ ≤ 2*m.extent := by
  obtain ⟨hx,hy⟩ := extent_bound hs
  have he := pair_dist m.triple ((X.binary m).q t) (X.third.q t)
  have he' : ‖(X.binary m).q t - (X.cluster m).q t‖ ≤ m.extent := he.1.trans hy
  have hu := pair_dist m.pair (X.first.q t) (X.second.q t)
  rw [two_mul]
  fin_cases i
  · exact (norm_sub_le_norm_sub_add_norm_sub _ ((X.binary m).q t) _).trans
      (add_le_add (hu.1.trans hx) he')
  · exact (norm_sub_le_norm_sub_add_norm_sub _ ((X.binary m).q t) _).trans
      (add_le_add (hu.2.trans hx) he')
  · exact (he.2.trans hy).trans (le_add_of_nonneg_right m.extent_pos.le)

variable {q : ℝ}

structure Isolated (X : System) (m : Masses) (q t : ℝ) : Prop where
  size : X.size m t ≤ 2
  gap : q ≤ X.clearance₃ m t
  large : 4*m.extent ≤ q

namespace Isolated

lemma positive (h : X.Isolated m q t) : 0 < q := by linarith [m.extent_pos,h.large]

lemma far (h : X.Isolated m q t) (j : Fin 2) :
    q ≤ ‖X.externalPair t j-(X.cluster m).q t‖ := by
  have he := le_min_iff.mp (le_min_iff.mp h.gap).2
  fin_cases j
  · exact he.1
  · exact he.2

lemma close (h : X.Isolated m q t) (i : Fin 3) :
    ‖X.internal t i-(X.cluster m).q t‖ ≤ q/2 :=
  (cluster_extent h.size i).trans (by linarith [h.large])

lemma between (h : X.Isolated m q t) (i : Fin 3) (j : Fin 2) :
    q/2 ≤ ‖X.externalPair t j-X.internal t i‖ := by
  linarith only [h.close i,h.far j,norm_sub_le_norm_sub_add_norm_sub
    (X.externalPair t j) (X.internal t i) ((X.cluster m).q t)]

end Isolated
end System
end TruthMines.FiveBody
