module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ReplicaSeam
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSeamGap

/-!
# Transfer extraction using two replicas of an auxiliary law

No eigenbasis is asked for in the auxiliary law. The hypotheses record
the overlap, matching, and covariance estimates of two bounded insertions
and the scalar comparison of temporal partition ratios. The spatial
periods may enter all constants except the asymptotic rate.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ReplicaSeam

open Filter Set WilsonTransfer

/-- If two independent copies assign at least half their probability to a
good set partitioned into a fixed finite family of cells, the event that
both are good and in the same cell has uniformly positive probability. -/
theorem overlap_cells {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : 1/2 ≤ ∑ i, p i) :
    (1:ℝ)/4 ≤ (Fintype.card ι : ℝ) * ∑ i, (p i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) p
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact (show (1:ℝ)/4 ≤ (∑ i, p i)^2 by nlinarith).trans h

/-- A and B are the *original* short and long partition functions.
The auxiliary ratio r is the long integral divided by the squared short
integral, after omitting any common scalar. Each triple contains the
expectations of the two insertions and of their product. -/
structure Comparison (A B c ε : ℝ) where
  r : ℝ
  u : ℝ
  v : ℝ
  t : ℝ
  u' : ℝ
  v' : ℝ
  t' : ℝ
  range : r ∈ Icc (0 : ℝ) 2
  matchU : r*u' = u
  matchV : r*v' = v
  matchT : r*t' = t
  left : c ≤ u
  right : c ≤ v
  short : |t-u*v| ≤ ε
  long : |t'-u'*v'| ≤ ε
  error : |r - B/A^2| ≤ ε

/-- The two covariance errors and the scalar error combine into a
doubling estimate, with no inverse conditional density. -/
theorem Comparison.doubling {A B c ε : ℝ} (P : Comparison A B c ε)
    (ha : 0 < A) (hc : 0 < c) (hs : 2*ε ≤ c^2)
    (ht : 2*((10/c^2+1)*ε) ≤ 1) :
    A^2 ≤ (1+2*((10/c^2+1)*ε))*B := by
  have h := ratio_bound P.matchU P.matchV P.matchT P.range hc P.left P.right P.short P.long hs
  have hd : 1-B/A^2 ≤ (10/c^2+1)*ε := by
    rw [add_mul, div_mul_eq_mul_div]
    linarith [(abs_le.mp h).2, (abs_le.mp P.error).2]
  have hn : 0 ≤ (10/c^2+1)*ε := by
    have he := (abs_nonneg _).trans P.error
    positivity
  have hb : (1:ℝ)/2 ≤ B/A^2 := by linarith
  have hh : 1 ≤ (1+2*((10/c^2+1)*ε))* (B/A^2) := by
    linarith [mul_le_mul_of_nonneg_left hb hn]
  rw [← mul_div_assoc] at hh
  exact (one_le_div (sq_pos_of_pos ha)).mp hh

/-- Exponentially good comparisons on arbitrarily long cylinders give a
unique leading eigenvalue and a gap on the original physical Wilson space.
The onset of the estimates and C and c can depend on the spatial periods. -/
theorem physical_gap (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    {β : ℝ} (hβ : 0 ≤ β) (D : ℕ) [NeZero D] {q C c : ℝ}
    (hq : 0 ≤ q) (h1 : q < 1) (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Nonempty (Comparison (partitionFunction N (Fin.cons (D*n) S) β)
        (partitionFunction N (Fin.cons (2*(D*n)) S) β) c (C*q^n))) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (gaugeFixed (S := S) (N := N))) (lam : ι → ℝ) (i : ι),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, spatialPhysicalWilsonTransfer (S := S) (N := N) β (e j) = (lam j : ℂ) • e j) ∧
      0 < lam i ∧ ∀ j, j ≠ i → lam j ^ D ≤ q * lam i ^ D ∧ lam j < lam i := by
  refine WilsonSeamGap.wilson_gap N S hβ D hq h1
    (C := 2*((10/c^2+1)*C)) (by positivity) ?_
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq h1).const_mul C
  have hu := (ht.const_mul 2).eventually (gt_mem_nhds
    (show 2*(C*0) < c^2 by simpa using sq_pos_of_pos hc))
  have hv := ((ht.const_mul (10/c^2+1)).const_mul 2).eventually (gt_mem_nhds
    (show 2*((10/c^2+1)*(C*0)) < 1 by simp))
  filter_upwards [h, hu, hv] with n hn hsmall hsmall'
  intro inst
  obtain ⟨P⟩ := hn
  have he := P.doubling (partitionFunction_pos _ _ _) hc hsmall.le hsmall'.le
  simp only [mul_assoc] at he ⊢
  exact he

end TruthMines.Core.MeasureTheory.GaugeTheory.ReplicaSeam
