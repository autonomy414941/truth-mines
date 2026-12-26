module

public import TruthMines.Results.DigitIndependence.Indicial
public import TruthMines.Results.DigitIndependence.Translate

/-!
# A uniform gap theorem for binomial multiples of an algebraic series

Both the degree and the coefficient of a translating monomial may vary.
The bound depends only on the algebraic series. In the application,
a repetition at two positions corresponds to subtracting a translated
copy of a series from the original.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitIndependence.Series

open HahnSeries
open scoped Classical

variable {K : Type} [Field K] [Algebra ℝ K]

omit [Algebra ℝ K] in
private theorem shift_source {r t : ℝ} {x : K⟦ℝ⟧}
    (ht : t ∈ (single (-r) (1:K)*x).support) : t+r ∈ x.support := by
  rwa [mem_support, coeff_single_mul, one_mul, sub_neg_eq_add] at ht

private theorem Op.pair_source (A B : Op K) {r t : ℝ} {x : K⟦ℝ⟧}
    (ht : t ∈ (A.pair B r x).support) :
    ∃ a ∈ A.shifts, ∃ b ∈ B.shifts, ∃ u ∈ x.support, u+a+b = t+r := by
  change t ∈ (B.act (single (-r) (1:K) * A.act x)).support at ht
  obtain ⟨b,hb,v,hv,h⟩ := B.source ht
  obtain ⟨a,ha,u,hu,e⟩ := A.source (shift_source hv)
  exact ⟨a,ha,b,hb,u,hu,by linarith⟩

private theorem Op.gap (A B : Op K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k r : ℝ), 0 ≤ k → r ≤ k → ∀ P g : K⟦ℝ⟧,
      (∀ t ∈ P.support, t ≤ k) → (∀ t ∈ g.support, k + C < t) →
      A.pair B r (P + g) = 0 → g = 0 := by
  obtain ⟨a,ha⟩ := A.finite_shifts.bddBelow
  obtain ⟨a',ha'⟩ := A.finite_shifts.bddAbove
  obtain ⟨b,hb⟩ := B.finite_shifts.bddBelow
  obtain ⟨b',hb'⟩ := B.finite_shifts.bddAbove
  obtain ⟨u,hu⟩ := A.tail_injective
  obtain ⟨v,hv⟩ := B.tail_injective
  obtain ⟨C,hC⟩ := exists_gt (max (max u (v-a)) (max 0 (a'+b'-a-b)))
  simp only [max_lt_iff] at hC
  refine ⟨C,hC.2.1,fun k r hk hr P g hP hg h => ?_⟩
  rw [map_add, add_eq_zero_iff_eq_neg'] at h
  have he : A.pair B r g = 0 := by
    by_contra hn
    obtain ⟨t,ht⟩ := support_nonempty_iff.mpr hn
    obtain ⟨s,hs,d,hd,i,hi,ei⟩ := A.pair_source B ht
    rw [h, support_neg] at ht
    obtain ⟨s',hs',d',hd',j,hj,ej⟩ := A.pair_source B ht
    linarith only [ha hs, hb hd, ha' hs', hb' hd', hP j hj, hg i hi, ei, ej, hC.2.2]
  apply hu _ (fun t ht => by linarith only [hg t ht, hk, hC.1.1])
  have hz : single (-r) (1:K) * A.act g = 0 := by
    refine hv _ ?_ he
    intro t ht
    obtain ⟨s,hs,i,hi,ei⟩ := A.source (shift_source ht)
    linarith only [ha hs, hg i hi, ei, hr, hC.1.2]
  exact (mul_eq_zero.mp hz).resolve_left (single_ne_zero one_ne_zero)

/-- For an algebraic Hahn series f over the fraction field of finite
sums, a gap longer than C in (1-c T^r) f starting at any degree k ≥ max(0,r)
forces that series to terminate at k. -/
theorem gap [CharZero K] {f : K⟦ℝ⟧} (hf : IsAlgebraic (base K) f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k r : ℝ), 0 ≤ k → r ≤ k → ∀ (c : K) (P : K⟦ℝ⟧),
      (∀ t ∈ P.support, t ≤ k) → (∀ t ∈ ((1-single r c)*f - P).support, k+C < t) →
      (1-single r c)*f = P := by
  obtain ⟨A,B,h⟩ := two_equations hf
  obtain ⟨C,hC,hg⟩ := A.gap B
  exact ⟨C,hC,fun k r hk hr c P hP he => sub_eq_zero.mp
    (hg k r hk hr P _ hP he (by rw [add_sub_cancel, h]))⟩

end TruthMines.DigitIndependence.Series
