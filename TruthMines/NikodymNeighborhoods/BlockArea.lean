module

public import TruthMines.NikodymNeighborhoods.BandCover
public import TruthMines.NikodymNeighborhoods.Euclidean

/-!
# Pairing successive blocks

Two consecutive blocks supply the two orientations at the same radius.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.NikodymNeighborhoods.Uniform

def both (z : Plane → ℝ) (ε R : ℝ) : Set Plane :=
  {q | ∃ p ∈ square, ∃ t : ℝ, |t| ∈ Icc ε R ∧ ray z p t = q}

def whole (z : Plane → ℝ) : Set Plane :=
  {q | ∃ p ∈ square, ∃ t : ℝ, t ≠ 0 ∧ ray z p t = q}

def scaledLines (z : Plane → ℝ) (ε R δ : ℝ) :=
  ENNReal.ofReal (log (1/δ)) * volume (neighborhood δ (both z ε R))

lemma oriented (z : Plane → ℝ) (ε R : ℝ) (k : ℕ) :
    both z ε R ⊆ fan z k ε R ∪ fan z (k+1) ε R := by
  rintro q ⟨p,hp,t,⟨hl,hu⟩,rfl⟩
  have he : |side k * t| = |t| := by rw [abs_mul,abs_side,one_mul]
  rw [← he,abs_eq_max_neg,le_max_iff] at hl
  rcases hl with h|h
  · exact Or.inl ⟨p,hp,t,h,hu,rfl⟩
  · exact Or.inr ⟨p,hp,t,by rwa [side,neg_mul],hu,rfl⟩

def spread (R : ℝ) := 8 * factor R * ((R+2)-(-R-1))

lemma spread_pos {R : ℝ} (hR : 0 ≤ R) : 0 < spread R :=
  mul_pos (mul_pos (by norm_num) (factor_pos hR)) (by linarith)

namespace Schedule

variable (s : Schedule) {k : ℕ} {ε R δ : ℝ}

theorem area_end (hR : 0 ≤ R) (h : s.Visible ε k) (hδ : δ ≤ radius (k+1)) :
    volume (thickening δ (fan s.velocity k ε R)) ≤
      ENNReal.ofReal (spread R * s.count k / size k) := by
  let C := 8 * factor R * s.count k / size k
  apply le_trans (b := ENNReal.ofReal (C * ((R+2)-(-R-1))))
  · apply area_by_width isOpen_thickening.measurableSet (by linarith)
    · rintro ⟨x,y⟩ hu
      obtain ⟨_,⟨p,hp,t,ht,ht',rfl⟩,hd⟩ := mem_thickening_iff.mp hu
      exact (s.bounds_at_slice h hp ht ht' (hd.trans_le hδ)).1
    intro y
    let I := Finset.range (s.count k+1)
    refine le_trans ?_ (le_trans (measure_biUnion_finset_le (μ := (volume : Measure ℝ)) I
      (fun i => s.intervals R k i y)) ?_)
    · apply measure_mono
      intro x hx
      obtain ⟨_,⟨p,hp,t,ht,ht',rfl⟩,hd⟩ := mem_thickening_iff.mp hx
      exact mem_iUnion₂.mpr ⟨s.band k p,Finset.mem_range.mpr (s.band_range k hp),
        s.covered h hp ht ht' (hd.trans_le hδ)⟩
    apply (Finset.sum_le_sum (s := I) (fun i _ => s.intervals_bound hR k i y)).trans
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      div_nonneg (mul_pos (by norm_num) (s.cost_pos hR k i y)).le (Nat.cast_nonneg _)),
      ← Finset.sum_div,← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [s.cost_le hR k y]
  unfold C spread
  exact le_of_eq (by congr 1; ring)

theorem area_pair (hR : 0 ≤ R) (h : s.Visible ε k) (h' : s.Visible ε (k+1))
    (hδ : δ ≤ radius (k+2)) :
    volume (thickening δ (both s.velocity ε R)) ≤
      ENNReal.ofReal (5 * spread R * s.count (k+1) / size (k+1)) := by
  have H := measure_mono (μ := (volume : Measure Plane))
    (thickening_subset_of_subset δ (oriented s.velocity ε R k))
  rw [thickening_union] at H
  have h₀ := hδ.trans (radius_strict.antitone (Nat.le_succ (k+1)))
  apply (H.trans (measure_union_le ..)).trans
  apply (add_le_add (s.area_end hR h h₀) (s.area_end hR h' hδ)).trans
  have hs := spread_pos hR
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hc : (s.count k:ℝ) ≤ s.count (k+1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (s.mono (Nat.le_succ k))
  apply ENNReal.ofReal_le_ofReal
  rw [size_succ,Nat.cast_mul,Nat.cast_ofNat]
  have hn := size_pos k
  field_simp
  linarith only [hc]

end Schedule

end TruthMines.NikodymNeighborhoods.Uniform
