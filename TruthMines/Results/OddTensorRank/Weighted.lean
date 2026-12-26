module

public import TruthMines.Results.OddTensorRank.Penalty
public import TruthMines.Results.OddTensorRank.Spread

/-!
# A quadratic imbalance bound for the weighted geometric median

The variance estimate always gives a normalized cost at most one half.
It suffices on its own for short diameters. For longer ones the weighted
estimate along the diameter gives an additional bound.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel CAT TensorPrice TensorRate
open Set

namespace TruthMines.OddTensorRank

variable {K X S : Type} [Field K] [MetricSpace X] [Space X] [CompleteSpace X]
  [Fintype S] [Nonempty S]

private theorem weighted_center (x : S → X) (D : ℝ) (hd : ∀ i j, dist (x i) (x j) ≤ D)
    (a : S → ℝ) (hn : ∀ i, 0 ≤ a i) (ha : ∑ i, a i = 1)
    (hs : 2 * ∑ i, ∑ j, a i * a j * dist (x i) (x j) ≤ 1) :
    ∃ b : X, ∑ i, a i * dist (x i) b ≤ (1 + D) / 4 := by
  let F (z : X) := ∑ i, a i * dist (x i) z ^ 2
  have quad : Quad univ F := by
    intro u _ v _ t
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (cn u v t (x i)) (hn i)
    simp only [mul_sub,mul_add,mul_left_comm (a _) _ (dist _ _ ^ 2),
      Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.sum_mul,ha,one_mul] at h
    exact h
  have hb : BddBelow (F '' univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (sq_nonneg _)
  have hc : Continuous F := by unfold F; fun_prop
  have : Nonempty X := Nonempty.map x inferInstance
  obtain ⟨b, hb', hmin⟩ := quad.exists_min Geoconvex.univ isClosed_univ.isComplete
    univ_nonempty hb
    (fun r => isClosed_univ.inter (isClosed_le hc continuous_const))
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (quad.variance Geoconvex.univ hb' hmin (mem_univ (x i))) (hn i)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ha,one_mul,dist_comm b] at h
  have hproj : ∑ i, a i * F (x i) ≤ D * (∑ i, ∑ j, a i * a j * dist (x i) (x j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold F
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [dist_comm (x j)]
    linarith only [mul_le_mul_of_nonneg_left (hd i j)
      (mul_nonneg (mul_nonneg (hn i) (hn j)) (dist_nonneg (x := x i) (y := x j)))]
  have hD : 0 ≤ D := by
    obtain ⟨i⟩ := ‹Nonempty S›
    exact dist_nonneg.trans (hd i i)
  have he : 4 * F b ≤ D := by
    change F b + F b ≤ _ at h
    linarith only [h,hproj,mul_le_mul_of_nonneg_left hs hD]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (show dist (x i) b ≤ dist (x i) b ^ 2 + 1 / 4
      by nlinarith [sq_nonneg (dist (x i) b - 1 / 2)]) (hn i)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ha,one_mul] at hu
  refine ⟨b, ?_⟩
  unfold F at he
  linarith

theorem weighted_star [PriceHull] (law : FlatLaw) (p : Price K X)
    (e : p.d = dist) (hp : PairBound p) (x : S → X) (hw : p.width x ≤ 1)
    (a : S → ℝ) (hn : ∀ i, 0 ≤ a i) (ha : ∑ i, a i = 1) :
    ∃ y : X, ∑ i, a i * dist (x i) y ≤ rate (imbalance a) := by
  obtain ⟨⟨u,v⟩, _, h⟩ := Finset.univ.exists_max_image (fun z : S × S =>
    dist (x z.1) (x z.2)) Finset.univ_nonempty
  let D := dist (x u) (x v)
  have hd : ∀ i j, dist (x i) (x j) ≤ D := fun i j => h (i,j) (Finset.mem_univ _)
  have hu : D ≤ 1 := by simpa only [e,D] using (p.d_width x u v).trans hw
  have q := hp x hw a hn
  rw [e,ha,one_pow] at q
  obtain ⟨y,hy⟩ := weighted_center x D hd a hn ha q
  by_cases hc : (1+D)/4 ≤ rate (imbalance a)
  · exact ⟨y,hy.trans hc⟩
  have hD : 1-1/9 < D :=
    lt_of_not_ge (fun hh => hc (short_diameter hh (imbalance_nonneg a)))
  obtain ⟨g, ga, gb⟩ := Axis.between (x u) (x v) (show 0 < D by linarith) rfl
  have prof (i : S) : Profile D (g.radius (x i)) := by
    have hw' : p.width ![g.pt 0,g.pt D,x i] ≤ 1 := by
      apply le_trans _ hw
      apply p.width_mono
      rw [ga,gb,range_subset_iff]
      intro j
      fin_cases j <;> simp [mem_range]
    apply Axis.profile law g p e (x i) _ _ _ hw'
    · simpa only [Axis.radius,ga] using hd i u
    · simpa only [Axis.radius,gb] using hd i v
    · unfold Axis.radius
      simpa only [ga,gb,D] using hp.tripod e (g.pt 0) (g.pt D) (x i) hw'
  have r : √(1-D) ∈ Icc 0 (1/3) :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩⟩
  have he := Real.sq_sqrt (sub_nonneg.mpr hu)
  obtain ⟨t,_,ht⟩ := weighted_median_bound a hn ha r he (r := fun i => g.radius (x i)) prof
  refine ⟨g.pt t,ht.trans <| (long_diameter r (imbalance_nonneg a) he).trans ?_⟩
  unfold rate penalty at hc ⊢
  rw [add_min] at hc
  conv_rhs => rw [add_min]
  apply le_min _ le_rfl
  exact le_of_not_gt fun h' => hc (le_min (by linarith) (by linarith))

end TruthMines.OddTensorRank
