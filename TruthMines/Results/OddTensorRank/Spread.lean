module

public import TruthMines.Results.OddTensorRank.Median
public import TruthMines.Results.OddTensorRank.Tangent

/-!
# From a pairwise distance bound to an odd star bound

For small diameter use the CAT(0) variance inequality. For large diameter use
the pairwise bound on a specially weighted triple and take a median on the
diameter.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel CAT TensorPrice TensorRate
open Set

namespace TruthMines.OddTensorRank

variable {K X S : Type} [Field K] [MetricSpace X] [Space X] [CompleteSpace X]

/-- The arithmetic mean of the wire distances of two independent samples
is at most half the common label price. We only need the normalized form. -/
def PairBound {Y : Type} (p : Price K Y) : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → Y), p.width x ≤ 1 →
    ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
    2 * ∑ i, ∑ j, w i * w j * p.d (x i) (x j) ≤ (∑ i, w i) ^ 2

omit [Space X] [CompleteSpace X] in
theorem PairBound.tripod {p : Price K X} (hp : PairBound p) (e : p.d = dist)
    (a b z : X) (hw : p.width ![a, b, z] ≤ 1) :
    dist z a + dist z b ≤ 1 + √(1 - dist a b) := by
  let v := dist z a + dist z b - 1
  by_cases hv : 0 ≤ v
  · have h := hp ![a,b,z] hw ![1, 1, 2 * v] (by
      intro i
      fin_cases i <;> simp [hv])
    simp only [e, Fin.sum_univ_three] at h
    simp [dist_comm a z, dist_comm b z, dist_comm b a] at h
    have q : v ^ 2 ≤ 1 - dist a b := by
      unfold v at *
      nlinarith
    have r := Real.le_sqrt_of_sq_le q
    unfold v at r
    linarith
  · unfold v at hv
    linarith [Real.sqrt_nonneg (1 - dist a b)]

private theorem barycenter [Fintype S] [Nonempty S] (x : S → X)
    (D : ℝ) (hd : ∀ i j, dist (x i) (x j) ≤ D)
    (hs : 2 * ∑ i, ∑ j, dist (x i) (x j) ≤ (Fintype.card S : ℝ)^2) :
    ∃ b : X, ∑ i, dist (x i) b ≤ Fintype.card S * (1 + D) / 4 := by
  let n : ℝ := Fintype.card S
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let F (z : X) := (∑ i, dist (x i) z ^ 2) / n
  have eq (z : X) : n * F z = ∑ i, dist (x i) z ^ 2 := mul_div_cancel₀ _ hn.ne'
  have quad : Quad univ F := by
    intro a _ b _ t
    apply le_of_mul_le_mul_left _ hn
    rw [eq, mul_sub, mul_add, mul_left_comm n _ (F a), mul_left_comm n _ (F b), eq, eq]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => cn a b t (x i)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [mul_left_comm n _ (dist a b ^ 2)]
    exact h
  have hb : BddBelow (F '' univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn.le
  have hc : Continuous F := by unfold F; fun_prop
  have : Nonempty X := Nonempty.map x inferInstance
  obtain ⟨b, hb', hmin⟩ := quad.exists_min Geoconvex.univ isClosed_univ.isComplete
    univ_nonempty hb
    (fun r => isClosed_univ.inter (isClosed_le hc continuous_const))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    quad.variance Geoconvex.univ hb' hmin (mem_univ (x i)))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    dist_comm b] at h
  rw [← eq b] at h
  have hproj : n * (∑ i, F (x i)) ≤ D * (∑ i, ∑ j, dist (x i) (x j)) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hd j i) dist_nonneg
  have hD : 0 ≤ D := by
    obtain ⟨i⟩ := ‹Nonempty S›
    exact dist_nonneg.trans (hd i i)
  have he : 4 * (n * F b) ≤ D * n := by
    apply le_of_mul_le_mul_left _ hn
    change n * F b + n * F b ≤ _ at h
    change _ ≤ n ^ 2 at hs
    linear_combination 2 * n * h + 2 * hproj + D * hs
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show dist (x i) b ≤ dist (x i) b ^ 2 + 1 / 4 by nlinarith [sq_nonneg (dist (x i) b - 1 / 2)])
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  rw [← eq b] at hu
  refine ⟨b, ?_⟩
  unfold n at he hu
  linarith

theorem star [Fintype S] [PriceHull] (law : FlatLaw) {m : ℕ} (hm : 0 < m)
    (hcard : Fintype.card S = 2 * m + 1) (p : Price K X)
    (e : p.d = dist) (hp : PairBound p) (x : S → X) (hw : p.width x ≤ 1) :
    ∃ y : X, ∑ i, dist (x i) y ≤ (m : ℝ) + 27 / m := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨a,b⟩, _, h⟩ := Finset.univ.exists_max_image (fun z : S × S =>
    dist (x z.1) (x z.2)) Finset.univ_nonempty
  let D := dist (x a) (x b)
  have hd : ∀ i j, dist (x i) (x j) ≤ D := fun i j => h (i,j) (Finset.mem_univ _)
  have hu : D ≤ 1 := by simpa only [e, D] using (p.d_width x a b).trans hw
  rcases le_total (1 - 1 / 121) D with hD|hD
  · obtain ⟨g, ga, gb⟩ := Axis.between (x a) (x b) (show 0 < D by linarith) rfl
    have prof (i : S) : Profile D (g.radius (x i)) := by
      have hw' : p.width ![g.pt 0, g.pt D, x i] ≤ 1 := by
        apply le_trans _ hw
        apply p.width_mono
        rw [ga, gb, range_subset_iff]
        intro j
        fin_cases j <;> simp [mem_range]
      apply Axis.profile law g p e (x i) _ _ _ hw'
      · simpa only [Axis.radius, ga] using hd i a
      · simpa only [Axis.radius, gb] using hd i b
      · unfold Axis.radius
        simpa only [ga, gb, D] using hp.tripod e (g.pt 0) (g.pt D) (x i) hw'
    obtain ⟨t, _, ht⟩ := median_bound hm hcard ⟨hD, hu⟩ (r := fun i => g.radius (x i)) prof
    exact ⟨g.pt t, ht⟩
  · have q := hp x hw (fun _ => 1) (fun _ => zero_le_one)
    simp only [e, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at q
    obtain ⟨y, hy⟩ := barycenter x D hd q
    refine ⟨y, hy.trans ?_⟩
    rw [hcard]
    push_cast
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [← sub_le_iff_le_add', le_div_iff₀ hm']
    nlinarith [mul_le_mul_of_nonneg_right hD (show 0 ≤ (2 * (m : ℝ) + 1) * m by positivity),
      sq_nonneg ((m : ℝ) - 60)]

end TruthMines.OddTensorRank
