module

public import TruthMines.Results.NikodymNeighborhoods.Projection

/-!
# Uniform covers for the horizontal sections of one band
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

def factor (R : ℝ) := 108 + 24*R

lemma factor_pos {R : ℝ} (hR : 0 ≤ R) : 0 < factor R := by unfold factor; positivity

namespace Schedule

variable (s : Schedule) {k : ℕ} {p : Plane} {y R : ℝ}

def cost (R : ℝ) (k i : ℕ) (y : ℝ) :=
  factor R * weight (s.width k) (s.height k i y)

def intervals (R : ℝ) (k i : ℕ) (y : ℝ) :=
  let j := s.stop k i y
  let r := s.cost R k i y * (radius k * dyad j / size k)
  ⋃ l ∈ s.prefixLines k i j, Icc (eval l y - r) (eval l y + r)

lemma cost_pos (hR : 0 ≤ R) (k i : ℕ) (y : ℝ) : 0 < s.cost R k i y :=
  mul_pos (factor_pos hR) (zero_lt_one.trans_le (weight_ge (s.width_pos k) _))

lemma cost_le (hR : 0 ≤ R) (k : ℕ) (y : ℝ) :
    ∑ i ∈ Finset.range (s.count k+1), s.cost R k i y ≤ 4 * factor R * s.count k := by
  simp only [cost,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (s.weight_sum k y) (factor_pos hR).le).trans_eq (by ring)

lemma covered {ε x t : ℝ} (h : s.Visible ε k) (hp : p ∈ square) (ht : ε ≤ side k * t)
    (ht' : |t| ≤ R) (hd : dist (x,y) (ray s.velocity p t) < radius (k+1)) :
    x ∈ s.intervals R k (s.band k p) y := by
  have hR := (abs_nonneg _).trans ht'
  obtain ⟨_,hl,hm,hu⟩ := s.bounds_at_slice h hp ht ht' hd
  let i := s.band k p
  let j := s.stop k i y
  let l := s.prefixLine k p j
  let b := radius k * dyad j / size k
  have hb : 0 ≤ b := div_nonneg (mul_pos (radius_pos _) (dyad_pos _)).le (Nat.cast_nonneg _)
  have h1 := (s.line_error hp ht' hd).trans
    (mul_le_mul_of_nonneg_left (tailScale_to_prefix k (s.stop_le hl))
      (show 0 ≤ 11+4*R by positivity))
  have h2 := s.projection_error hl
  have hh : |x - eval l y| ≤ s.cost R k i y * b := by
    apply (abs_sub_le x (eval (s.line p (k+1)) y) (eval l y)).trans
    apply (add_le_add h1 h2).trans
    change (11+4*R)*(4*b) + 4*price (s.height k i y)*b ≤ s.cost R k i y * b
    rw [← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ hb
    have hu' := price_le (s.width_pos k) hm hu hR
    have hw := weight_ge (s.width_pos k) (s.height k i y)
    unfold cost factor
    unfold i at hw ⊢
    linarith only [hu',mul_le_mul_of_nonneg_left hw (show 0 ≤ 11+4*R by positivity)]
  refine mem_iUnion₂.mpr ⟨l,s.prefixLine_mem k p j,?_⟩
  change x ∈ Icc (eval l y - s.cost R k i y * b) (eval l y + s.cost R k i y * b)
  rw [abs_le] at hh
  constructor <;> linarith

theorem intervals_bound (hR : 0 ≤ R) (k i : ℕ) (y : ℝ) :
    volume (s.intervals R k i y) ≤ ENNReal.ofReal (2*s.cost R k i y / size k) := by
  let j := s.stop k i y
  let r := s.cost R k i y * (radius k * dyad j / size k)
  apply (union_bound (s.prefixLines k i j)
    (fun l => Icc (eval l y-r) (eval l y+r)) (C := 2*r) ?_).trans
  · have hc : ((s.prefixLines k i j).card:ℝ) ≤ 2^(bits k+j) := by
      exact_mod_cast s.prefixLines_card k i j
    have hr : 0 < r := by
      have := radius_pos k
      have := dyad_pos j
      have := size_pos k
      have := s.cost_pos hR k i y
      unfold r
      positivity
    apply ENNReal.ofReal_le_ofReal
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    apply le_of_eq
    unfold r radius dyad
    rw [pow_add]
    field_simp
  intro l _
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
