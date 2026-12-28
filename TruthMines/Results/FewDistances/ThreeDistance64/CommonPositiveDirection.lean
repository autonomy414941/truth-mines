module

public import TruthMines.Results.FewDistances.ThreeDistance64.CommonDirection

/-! # Invertible planar coordinates for a common positive direction -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- The obstruction to cancelling three forms gives a common positive
direction, without assuming one evaluation pair is already (1,0). -/
theorem exists_positive_pair_of_no_three_cancelled {ι : Type*} (s : Finset ι) (e : ι) (he : e∈s)
    (a b : ι → ℝ)
    (hn : ∀ i∈s,∀ j∈s,∀ k∈s,∀ u v w : ℝ,0≤u → 0≤v → 0≤w → 0<u+v+w →
      u*a i+v*a j+w*a k≠0 ∨ u*b i+v*b j+w*b k≠0) :
    ∃ x y : ℝ,∀ i∈s,0<x*a i+y*b i := by
  have H (a b : ι → ℝ) (ha : a e≠0)
      (hn : ∀ i∈s,∀ j∈s,∀ k∈s,∀ u v w : ℝ,0≤u → 0≤v → 0≤w → 0<u+v+w →
        u*a i+v*a j+w*a k≠0 ∨ u*b i+v*b j+w*b k≠0) :
      ∃ x y : ℝ,∀ i∈s,0<x*a i+y*b i := by
    let A (i : ι) := a i/a e
    let B (i : ι) := b i-b e*A i
    have heA : A e=1 := div_self ha
    have heB : B e=0 := by simp [B,heA]
    have hN (i : ι) (hi : i∈s) (j : ι) (hj : j∈s) (k : ι) (hk : k∈s)
        (u v w : ℝ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (hpos : 0<u+v+w) :
        u*A i+v*A j+w*A k≠0 ∨ u*B i+v*B j+w*B k≠0 := by
      by_contra! h
      have h0 : u*A i+v*A j+w*A k=(u*a i+v*a j+w*a k)/a e := by
        simp only [A,mul_div_assoc,add_div]
      have h1 : u*B i+v*B j+w*B k=(u*b i+v*b j+w*b k)-b e*(u*A i+v*A j+w*A k) := by
        simp only [B]
        ring
      obtain ⟨hA0,hB0⟩ := h
      have ha0 : u*a i+v*a j+w*a k=0 := by
        rw [h0,div_eq_zero_iff] at hA0
        exact hA0.resolve_right ha
      have hA0 : u*A i+v*A j+w*A k=0 := by rw [h0,ha0,zero_div]
      have hb0 : u*b i+v*b j+w*b k=0 := by
        rw [h1,hA0,mul_zero,sub_zero] at hB0
        exact hB0
      exact (hn i hi j hj k hk u v w hu hv hw hpos).elim (fun hc => hc ha0) (fun hc => hc hb0)
    obtain ⟨θ,hθ⟩ := exists_common_slope_of_no_three_cancelled s A B e he heA heB hN
    refine ⟨(1-θ*b e)/a e, θ,?_⟩
    intro i hi
    have hI : (1-θ*b e)/a e*a i+θ*b i=A i+θ*B i := by
      simp only [A,B]
      field_simp [ha]
      ring
    rw [hI]
    exact hθ i hi
  by_cases h : a e=0
  · have h' : b e≠0 := by
      have h0 := hn e he e he e he 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simpa [h] using h0
    obtain ⟨y,x,hxy⟩ := H b a h' (fun i hi j hj k hk u v w hu hv hw hp =>
      (hn i hi j hj k hk u v w hu hv hw hp).symm)
    exact ⟨x,y,fun i hi => by simpa only [add_comm] using hxy i hi⟩
  · exact H a b h hn

end TruthMines.FewDistances.ThreeDistance64
