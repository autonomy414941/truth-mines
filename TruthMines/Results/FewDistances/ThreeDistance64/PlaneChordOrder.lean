module

public import TruthMines.Results.FewDistances.ThreeDistance64.PlanarCrossing
public import Mathlib.Analysis.Convex.Combination

/-! # The middle abscissa determines the sign of a projected triangle -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- The affine interpolation of two planar points at a given abscissa. -/
noncomputable def chordPointAt (a c : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  let t := (x-a.1)/(c.1-a.1)
  (1-t) • a+t • c

theorem chordPointAt_fst (a c : ℝ × ℝ) (x : ℝ) (h : a.1<c.1) :
    (chordPointAt a c x).1=x := by
  suffices H : ((x-a.1)/(c.1-a.1))*(c.1-a.1)=x-a.1 by
    change (1-(x-a.1)/(c.1-a.1))*a.1+((x-a.1)/(c.1-a.1))*c.1=x
    linarith only [H]
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')

private theorem chordPointAt_mem_convex {C : Set (ℝ × ℝ)}
    (hC : Convex ℝ C) {a c : ℝ × ℝ} {x : ℝ}
    (ha : a∈C) (hc : c∈C) (hac : a.1<c.1) (hax : a.1≤x) (hxc : x≤c.1) :
    chordPointAt a c x∈C := by
  let t := (x-a.1)/(c.1-a.1)
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hac.le)
  have ht' : t≤1 := (div_le_one (sub_pos.mpr hac)).mpr (by linarith only [hxc])
  exact hC ha hc (sub_nonneg.mpr ht') ht (by linarith : 1-t+t=1)

/-- A point outside a convex set and vertically aligned with two
members must be strictly above both or strictly below both. -/
private theorem vertical_sides_of_not_convex_member {C : Set (ℝ × ℝ)}
    (hC : Convex ℝ C) {a b p : ℝ × ℝ} (ha : a∈C) (hb : b∈C) (hp : p∉C)
    (hxa : a.1=p.1) (hxb : b.1=p.1) :
    (p.2<a.2 ∧ p.2<b.2) ∨ (a.2<p.2 ∧ b.2<p.2) := by
  have hExclude (A B : ℝ × ℝ) (hA : A∈C) (hB : B∈C) (hXA : A.1=p.1) (hXB : B.1=p.1)
      (hlo : A.2≤p.2) (hhi : p.2≤B.2) : False := by
    by_cases h : A.2<B.2
    · let t := (p.2-A.2)/(B.2-A.2)
      have ht : 0≤t := div_nonneg (by linarith only [hlo]) (by linarith only [h])
      have ht' : t≤1 := (div_le_one (sub_pos.mpr h)).mpr (by linarith only [hhi])
      have htY : t*(B.2-A.2)=p.2-A.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
      have hEq : (1-t) • A+t • B=p := Prod.ext (by
        change (1-t)*A.1+t*B.1=p.1
        rw [hXA,hXB]
        ring) (by
        change (1-t)*A.2+t*B.2=p.2
        linarith only [htY])
      exact hp (hEq ▸ hC hA hB (sub_nonneg.mpr ht') ht (by linarith : 1-t+t=1))
    · have hpA : p=A := Prod.ext hXA.symm (by linarith only [hlo,hhi,le_of_not_gt h])
      exact hp (hpA.symm ▸ hA)
  by_cases h : p.2<a.2
  · refine Or.inl ⟨h,?_⟩
    by_contra! hh
    exact hExclude b a hb ha hxb hxa hh h.le
  · have h' := le_of_not_gt h
    refine Or.inr ⟨?_,?_⟩
    · by_contra! hh
      exact hExclude a a ha ha hxa hxa h' hh
    · by_contra! hh
      exact hExclude a b ha hb hxa hxb h' hh

/-- At the middle abscissa, both chords through other marks lie on
the same side of the extreme mark. -/
theorem chord_points_same_side_of_extreme {S : Set (ℝ × ℝ)}
    {a b c L R : ℝ × ℝ} (hExt : b∉convexHull ℝ (S \ {b}))
    (ha : a∈S \ {b}) (hc : c∈S \ {b}) (hL : L∈S \ {b}) (hR : R∈S \ {b})
    (hab : a.1<b.1) (hbc : b.1<c.1) (hLb : L.1<b.1) (hbR : b.1<R.1) :
    (b.2<(chordPointAt a c b.1).2 ∧ b.2<(chordPointAt L R b.1).2) ∨
      ((chordPointAt a c b.1).2<b.2 ∧ (chordPointAt L R b.1).2<b.2) := by
  have hC := convex_convexHull ℝ (S \ {b})
  apply vertical_sides_of_not_convex_member hC
    (chordPointAt_mem_convex hC (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hc)
      (hab.trans hbc) hab.le hbc.le)
    (chordPointAt_mem_convex hC (subset_convexHull ℝ _ hL) (subset_convexHull ℝ _ hR)
      (hLb.trans hbR) hLb.le hbR.le) hExt
  · exact chordPointAt_fst _ _ _ (hab.trans hbc)
  · exact chordPointAt_fst _ _ _ (hLb.trans hbR)

theorem projected_area_eq_chord_height {a b c : ℝ × ℝ} (hac : a.1<c.1) :
    projectedArea (b-a) (c-a)=(c.1-a.1)*((chordPointAt a c b.1).2-b.2) := by
  let t := (b.1-a.1)/(c.1-a.1)
  have ht : t*(c.1-a.1)=b.1-a.1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hac.ne')
  change (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)=
    (c.1-a.1)*((1-t)*a.2+t*c.2-b.2)
  rw [← ht]
  ring

/-- Under strictly increasing abscissae, the lower middle point gives
positive area and the upper middle point gives negative area. -/
theorem projected_area_sign_of_extreme_middle {S : Set (ℝ × ℝ)}
    {a b c L R : ℝ × ℝ} (hExt : b∉convexHull ℝ (S \ {b}))
    (ha : a∈S \ {b}) (hc : c∈S \ {b}) (hL : L∈S \ {b}) (hR : R∈S \ {b})
    (hab : a.1<b.1) (hbc : b.1<c.1) (hLb : L.1<b.1) (hbR : b.1<R.1) :
    (0<projectedArea (b-a) (c-a) ∧ b.2<(chordPointAt L R b.1).2) ∨
      (projectedArea (b-a) (c-a)<0 ∧ (chordPointAt L R b.1).2<b.2) := by
  rw [projected_area_eq_chord_height (hab.trans hbc)]
  rcases chord_points_same_side_of_extreme hExt ha hc hL hR hab hbc hLb hbR with h|h
  · exact Or.inl ⟨mul_pos (sub_pos.mpr (hab.trans hbc)) (sub_pos.mpr h.1),h.2⟩
  · exact Or.inr ⟨mul_neg_of_pos_of_neg (sub_pos.mpr (hab.trans hbc)) (sub_neg.mpr h.1),h.2⟩

end TruthMines.FewDistances.ThreeDistance64
