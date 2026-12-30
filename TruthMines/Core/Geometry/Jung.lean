module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Order.Compact


/-!
# Jung's enclosing-ball bound

Adapted from `Formalization/JungsTheorem.lean` in
[sneed-and-feed/lean-theorems-2](https://github.com/sneed-and-feed/lean-theorems-2/blob/4802ac1ed552f6e688375205e795681465133826/Formalization/JungsTheorem.lean)
(CC0 1.0). A maximizer of weighted squared pairwise distance gives the small-set
bound. Helly's theorem then supplies a common centre for all points.
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace
open Classical

namespace TruthMines.Core.Geometry.Jung

variable {d : ℕ}

/-- Predicate asserting that the closed Euclidean ball $\bar{B}(c, R)$ encloses the set $S$. -/
def IsEnclosingBall (S : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) : Prop :=
  S ⊆ Metric.closedBall c R

/-- Jung's dimensional constant $J_d = \sqrt{\frac{d}{2(d+1)}}$. -/
noncomputable def jungsConstant (d : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ) / (2 * (d + 1 : ℝ)))

/-- Non-negativity of the Jung constant. -/
theorem jungsConstant_nonneg (d : ℕ) : 0 ≤ jungsConstant d :=
  Real.sqrt_nonneg _

private abbrev weights (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private theorem isCompact_weights (ι : Type*) [Fintype ι] : IsCompact (weights ι) := by
  have h := isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at h
  convert h using 1
  ext w
  simp [weights]

namespace JungsTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

private def G (p : ι → E) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * ‖p i - p j‖ ^ 2

omit [InnerProductSpace ℝ E] in
private lemma continuous_G (p : ι → E) : Continuous (G p) := by
  unfold G; continuity

private lemma sum_sub_weighted (p : ι → E) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    ∑ i, w i • (p i - ∑ j, w j • p j) = (0 : E) := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul, sub_self]

private lemma sum_dist_sq_eq (p : ι → E) (w : ι → ℝ) (hw : ∑ i, w i = 1) (k : ι) :
    let c := ∑ i, w i • p i
    ∑ i, w i * ‖p i - p k‖ ^ 2 = (∑ i, w i * ‖p i - c‖ ^ 2) + ‖p k - c‖ ^ 2 := by
  intro c
  have H (i : ι) : ‖p i - p k‖ ^ 2 = ‖p i - c‖ ^ 2 - 2 * ⟪p i - c, p k - c⟫ + ‖p k - c‖ ^ 2 := by
    rw [← sub_sub_sub_cancel_right (p i) (p k) c, norm_sub_sq_real]
  have h_inner : ∑ i, w i * (2 * ⟪p i - c, p k - c⟫) = 0 := by
    have : ∑ i, w i * (2 * ⟪p i - c, p k - c⟫) = 2 * ⟪∑ i, w i • (p i - c), p k - c⟫ := by
      rw [sum_inner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
    rw [this, sum_sub_weighted p w hw, inner_zero_left, mul_zero]
  have hd (i : ι) : w i * (‖p i - c‖ ^ 2 - 2 * ⟪p i - c, p k - c⟫ + ‖p k - c‖ ^ 2) =
    w i * ‖p i - c‖ ^ 2 - w i * (2 * ⟪p i - c, p k - c⟫) + w i * ‖p k - c‖ ^ 2 := by ring
  simp_rw [H, hd, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    h_inner, sub_zero, ← Finset.sum_mul, hw, one_mul]

private lemma lagrange_dist_sq (p : ι → E) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    let c := ∑ i, w i • p i
    G p w = 2 * ∑ i, w i * ‖p i - c‖ ^ 2 := by
  intro c
  have : G p w = ∑ j, w j * ∑ i, w i * ‖p i - p j‖ ^ 2 := by
    simp_rw [G, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  simp_rw [sum_dist_sq_eq p w hw, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  ring

omit [InnerProductSpace ℝ E] in
private lemma G_perturb (p : ι → E) (w : ι → ℝ) (k : ι) (t : ℝ) :
    G p (fun i => (1 - t) * w i + t * (if i = k then 1 else 0)) =
      (1 - t) ^ 2 * G p w + 2 * t * (1 - t) * (∑ i, w i * ‖p i - p k‖ ^ 2) := by
  have H (i j : ι) :
      ((1 - t) * w i + t * (if i = k then 1 else 0)) *
      ((1 - t) * w j + t * (if j = k then 1 else 0)) * ‖p i - p j‖ ^ 2 =
      (1 - t) ^ 2 * (w i * w j * ‖p i - p j‖ ^ 2) +
      t * (1 - t) * (w i * ((if j = k then 1 else 0) * ‖p i - p j‖ ^ 2)) +
      t * (1 - t) * (w j * ((if i = k then 1 else 0) * ‖p i - p j‖ ^ 2)) +
      t ^ 2 * ((if i = k then 1 else 0) * (if j = k then 1 else 0) * ‖p i - p j‖ ^ 2) := by
    split_ifs <;> ring
  rw [G]
  simp_rw [H, Finset.sum_add_distrib]
  have h4 : ∑ i, ∑ j, (t ^ 2 * ((if i = k then (1 : ℝ) else 0) * (if j = k then 1 else 0) * ‖p i - p j‖ ^ 2)) = 0 := by simp
  have h2 : (∑ i, ∑ j, (t * (1 - t) * (w i * ((if j = k then (1 : ℝ) else 0) * ‖p i - p j‖ ^ 2)))) =
      t * (1 - t) * ∑ i, w i * ‖p i - p k‖ ^ 2 := by simp [← Finset.mul_sum]
  have h3 : (∑ i, ∑ j, (t * (1 - t) * (w j * ((if i = k then (1 : ℝ) else 0) * ‖p i - p j‖ ^ 2)))) =
      t * (1 - t) * ∑ i, w i * ‖p i - p k‖ ^ 2 := by simp [← Finset.mul_sum, norm_sub_rev]
  have h1 : (∑ i, ∑ j, ((1 - t) ^ 2 * (w i * w j * ‖p i - p j‖ ^ 2)) : ℝ) =
      (1 - t) ^ 2 * G p w := by simp [G, ← Finset.mul_sum]
  rw [h1, h2, h3, h4]
  ring

private lemma mem_stdSimplex_perturb {w : ι → ℝ} (hw : w ∈ weights ι) (k : ι) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun i => (1 - t) * w i + t * (if i = k then 1 else 0)) ∈ weights ι := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hw.1 i))
    (mul_nonneg ht0 (by split_ifs <;> norm_num)), ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw.2]

private lemma le_of_forall_one_sub_mul_le {A M : ℝ} (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) * A ≤ M) : A ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hA0 : A = 0
  · have := h (1/2) (by norm_num) (by norm_num); linarith
  have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have h_pos : 0 < A + ε := add_pos hA_pos hε
  have ht0 : 0 < ε / (A + ε) := div_pos hε h_pos
  have ht1 : ε / (A + ε) < 1 := (div_lt_one h_pos).mpr (lt_add_of_pos_left _ hA_pos)
  have h_le := h _ ht0 ht1
  have : A - ε ≤ (1 - ε / (A + ε)) * A := by
    rw [sub_mul, one_mul, sub_le_sub_iff_left, div_mul_eq_mul_div, div_le_iff₀ h_pos]
    nlinarith
  linarith

private lemma perturb_bound_of_max {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (p : ι → E) {w : ι → ℝ} (hw : w ∈ weights ι)
    (hmax : IsMaxOn (JungsTheorem.G p) (weights ι) w) (k : ι) :
    let c := ∑ i, w i • p i
    ‖p k - c‖ ^ 2 ≤ (1 / 2) * JungsTheorem.G p w := by
  intro c
  refine JungsTheorem.le_of_forall_one_sub_mul_le (sq_nonneg _) fun t ht0 ht1 => ?_
  have h_le : JungsTheorem.G p _ ≤ JungsTheorem.G p w :=
    hmax (JungsTheorem.mem_stdSimplex_perturb hw k (le_of_lt ht0) (le_of_lt ht1))
  rw [JungsTheorem.G_perturb, JungsTheorem.sum_dist_sq_eq p w hw.2] at h_le
  have h_lag := JungsTheorem.lagrange_dist_sq p w hw.2
  nlinarith

private lemma sum_sq_ge_card (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    1 ≤ (Fintype.card ι : ℝ) * ∑ i, (w i) ^ 2 := by
  simpa [hw] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) w

private lemma sum_pair_eq (w : ι → ℝ) :
    (∑ i, ∑ j, if i ≠ j then w i * w j else 0) = (∑ i, w i) ^ 2 - ∑ i, (w i) ^ 2 := by
  have H (i : ι) : (∑ j, if i ≠ j then w i * w j else 0) = w i * (∑ j, w j) - (w i) ^ 2 := by
    have hj (j : ι) : w i * w j = (if i ≠ j then w i * w j else 0) + (if i = j then (w i) ^ 2 else 0) := by
      by_cases h : i = j <;> simp [h, sq]
    have hsum : (∑ j, w i * w j) = (∑ j, if i ≠ j then w i * w j else 0) + (w i) ^ 2 := by
      have : (∑ j, w i * w j) = (∑ j, if i ≠ j then w i * w j else 0) + (∑ j, if i = j then (w i) ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hj j)
      rw [this, add_right_inj]
      simp
    rw [← Finset.mul_sum] at hsum
    linarith
  simp_rw [H, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

private lemma sum_pair_le [Nonempty ι] (w : ι → ℝ) (hw1 : ∑ i, w i = 1) :
    (∑ i, ∑ j, if i ≠ j then w i * w j else 0) ≤ 1 - 1 / (Fintype.card ι : ℝ) := by
  rw [sum_pair_eq w, hw1, one_pow]
  have h_cs := sum_sq_ge_card w hw1
  have h_card_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [sub_le_sub_iff_left, div_le_iff₀ h_card_pos]
  linarith

private lemma one_sub_one_div_card_le (m d : ℕ) (hm_pos : 0 < m) (hm_le : m ≤ d + 1) :
    1 - 1 / (m : ℝ) ≤ (d : ℝ) / (d + 1 : ℝ) := by
  have hm_rpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_le_r : (m : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hm_le
  have h_inv := one_div_le_one_div_of_le hm_rpos hm_le_r
  have h_id : 1 - 1 / ((d : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 1) := by
    rw [sub_eq_iff_eq_add', ← add_div, add_comm 1 (d : ℝ), div_self (ne_of_gt (by positivity))]
  linarith

omit [InnerProductSpace ℝ E] in
private lemma G_eq_sum_ne (p : ι → E) (w : ι → ℝ) :
    G p w = ∑ i, ∑ j, if i ≠ j then w i * w j * ‖p i - p j‖ ^ 2 else 0 := by
  rw [G]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases h : i = j <;> simp [h]

omit [InnerProductSpace ℝ E] in
private lemma G_le_diam_sq (p : ι → E) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    {D : ℝ} (hD : ∀ i j, ‖p i - p j‖ ≤ D) :
    G p w ≤ D ^ 2 * ∑ i, ∑ j, if i ≠ j then w i * w j else 0 := by
  rw [G_eq_sum_ne, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h : i = j <;> simp [h]
  have : ‖p i - p j‖ ^ 2 ≤ D ^ 2 := by nlinarith [hD i j, norm_nonneg (p i - p j)]
  have : 0 ≤ w i * w j := mul_nonneg (hw0 i) (hw0 j)
  nlinarith

end JungsTheorem

/--
**Jung's Simplex Property (1901)**:
Any finite subset of at most $d + 1$ points in $\mathbb{R}^d$ of diameter $D$ can be enclosed
in a closed ball of radius $J_d \cdot D$.
-/
theorem jungs_simplex_enclosing (d : ℕ) (T : Finset (EuclideanSpace ℝ (Fin d)))
    (h_card : T.card ≤ d + 1) :
    ∃ c : EuclideanSpace ℝ (Fin d),
      (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall c (jungsConstant d * Metric.diam (T : Set (EuclideanSpace ℝ (Fin d)))) := by
  by_cases hT : T.Nonempty
  · let ι := {x // x ∈ T}
    have : Fintype ι := inferInstance
    have : Nonempty ι := hT.to_subtype
    let p : ι → EuclideanSpace ℝ (Fin d) := fun x => x.val
    let D := Metric.diam (T : Set (EuclideanSpace ℝ (Fin d)))
    have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
    have hpD (i j : ι) : ‖p i - p j‖ ≤ D := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (Set.toFinite (T : Set (EuclideanSpace ℝ (Fin d)))).isBounded
        (Finset.mem_coe.mpr i.2) (Finset.mem_coe.mpr j.2)
    have h_cpt : IsCompact (weights ι) := isCompact_weights ι
    inhabit ι
    have h_ne : (weights ι).Nonempty := ⟨Pi.single default 1, ⟨fun i => by
      simp [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩⟩
    obtain ⟨w, hw, hmax⟩ := h_cpt.exists_isMaxOn h_ne (JungsTheorem.continuous_G p).continuousOn
    let c := ∑ i, w i • p i
    refine ⟨c, ?_⟩
    intro x hx
    let k : ι := ⟨x, hx⟩
    have h_dist_sq : ‖p k - c‖ ^ 2 ≤ (jungsConstant d * D) ^ 2 := by
      have h1 : ‖p k - c‖ ^ 2 ≤ (1 / 2) * JungsTheorem.G p w :=
        JungsTheorem.perturb_bound_of_max p hw hmax k
      have h2 : JungsTheorem.G p w ≤ D ^ 2 * (1 - 1 / (Fintype.card ι : ℝ)) := by
        have := JungsTheorem.G_le_diam_sq p w hw.1 hpD
        have := JungsTheorem.sum_pair_le w hw.2
        nlinarith [sq_nonneg D]
      have h3 : 1 - 1 / (Fintype.card ι : ℝ) ≤ (d : ℝ) / (d + 1 : ℝ) :=
        JungsTheorem.one_sub_one_div_card_le _ d Fintype.card_pos (by rwa [Fintype.card_coe])
      have h_id : (1 / 2 : ℝ) * D ^ 2 * ((d : ℝ) / (d + 1 : ℝ)) = (jungsConstant d * D) ^ 2 := by
        rw [jungsConstant, mul_pow, Real.sq_sqrt (by positivity)]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      nlinarith [sq_nonneg D]
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    have h_sqrt := Real.sqrt_le_sqrt h_dist_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (jungsConstant_nonneg d) hD_nonneg)] at h_sqrt
    rwa [norm_sub_rev] at h_sqrt
  · rw [Finset.nonempty_iff_ne_empty, not_not] at hT
    refine ⟨0, by rw [hT, Finset.coe_empty]; exact Set.empty_subset _⟩

/--
**Helly Reduction for Enclosing Euclidean Balls**:
Given a collection of closed balls of fixed radius $R$ in $\mathbb{R}^d$, if every sub-family
of at most $d + 1$ balls has a non-empty intersection, then all balls in the family share a common point.
-/
theorem jungs_theorem_via_helly (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_nonempty : S.Nonempty) (R : ℝ)
    (h_helly : ∀ (I : Finset S), I.card ≤ d + 1 →
      (⋂ (i : S) (_ : i ∈ I), Metric.closedBall i.val R).Nonempty) :
    ∃ c : EuclideanSpace ℝ (Fin d), IsEnclosingBall S c R := by
  have : Nonempty S := hS_nonempty.to_subtype
  obtain ⟨c, hc⟩ := Convex.helly_theorem_compact'
    (fun (i : S) => convex_closedBall i.val R)
    (fun (i : S) => ProperSpace.isCompact_closedBall i.val R)
    (fun I hI => by rw [finrank_euclideanSpace, Fintype.card_fin] at hI; exact h_helly I hI)
  refine ⟨c, fun x hx => ?_⟩
  have := Set.mem_iInter.mp hc ⟨x, hx⟩
  rwa [Metric.mem_closedBall, dist_comm, ← Metric.mem_closedBall] at this

/--
**Jung's Theorem (1901)**:
For any non-empty bounded subset $S \subset \mathbb{R}^d$, there exists a center point
$c \in \mathbb{R}^d$ such that the closed ball of radius
$R = \sqrt{\frac{d}{2(d+1)}} \operatorname{diam}(S)$ encloses $S$:
$$S \subseteq \bar{B}\left(c, \sqrt{\frac{d}{2(d+1)}} \operatorname{diam}(S)\right)$$
-/
theorem jungs_theorem (d : ℕ) [NeZero d] (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS_nonempty : S.Nonempty) (hS_bdd : Bornology.IsBounded S) :
    ∃ c : EuclideanSpace ℝ (Fin d), IsEnclosingBall S c (jungsConstant d * Metric.diam S) := by
  let R := jungsConstant d * Metric.diam S
  apply jungs_theorem_via_helly d S hS_nonempty R
  intro I hI
  let T : Finset (EuclideanSpace ℝ (Fin d)) := I.image Subtype.val
  have hT_card : T.card ≤ d + 1 := Finset.card_image_le.trans hI
  obtain ⟨c, hc⟩ := jungs_simplex_enclosing d T hT_card
  have hT_sub_S : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S := by
    intro x hx
    obtain ⟨⟨y, hyS⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hyS
  have h_rad_le : jungsConstant d * Metric.diam (T : Set (EuclideanSpace ℝ (Fin d))) ≤ R :=
    mul_le_mul_of_nonneg_left (Metric.diam_mono hT_sub_S hS_bdd) (jungsConstant_nonneg d)
  refine ⟨c, ?_⟩
  simp only [Set.mem_iInter]
  intro ⟨x, hxS⟩ hxI
  have hx_ball := hc (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxI))
  rw [Metric.mem_closedBall] at hx_ball
  rw [Metric.mem_closedBall, dist_comm]
  exact hx_ball.trans h_rad_le

end TruthMines.Core.Geometry.Jung
