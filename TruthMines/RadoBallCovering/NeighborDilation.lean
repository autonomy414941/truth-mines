import TruthMines.RadoBallCovering.ExponentialBound

/-!
# An obstruction to covering by dilates of many neighbors

Section 6(2) of [Dall'Ara and Dumitrescu](https://arxiv.org/pdf/2609.25288v3)
asks about the dilation required to cover a ball by the dilates of any
`m` interior-disjoint neighbors. Even for exponentially many neighbors the
required dilation can exceed the base in the reflected-pair bound.

Select a large packing with centers on a sphere of radius `√3`, using the
covering ratio on a finite cover of a thick annulus. Lifting the packing to
height one makes the balls tangent to a central ball. Its opposite pole is
at distance `√7` from every lifted center.
-/

set_option autoImplicit false

noncomputable section

namespace TruthMines.RadoBallCovering

open MeasureTheory Set Filter
open TruthMines.RadoDiskCovering (unionClosedBalls)

local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

/-- A candidate dilation in the definition of the many-neighbor constant.
The neighbors have disjoint interiors and each meets the central closed ball. -/
def NeighborDilation (d m : ℕ) (ρ : ℝ) : Prop :=
  ∀ (z : E d) (X : Finset (E d)), X.card = m →
    (∀ x ∈ X, ¬Disjoint (Metric.closedBall z 1) (Metric.closedBall x 1)) →
    (X : Set (E d)).PairwiseDisjoint (fun x => Metric.ball x 1) →
    Metric.closedBall z 1 ⊆ unionClosedBalls X ρ

variable {n : ℕ}

/-- A finite cover of the part of the ball of radius `t` outside the unit ball,
using only centers of norm `√3`. -/
private theorem annulus_cover {t : ℝ} (ht : t < 1 + Real.sqrt 3) :
    ∃ X : Finset (E n), (∀ x ∈ X, ‖x‖ = Real.sqrt 3) ∧
      Metric.closedBall (0 : E n) t ⊆ Metric.closedBall 0 1 ∪ unionClosedBalls X 1 := by
  let D := Metric.closedBall (0 : E n) t \ Metric.ball 0 1
  have hc : IsCompact D := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  let U := fun x : E n => Metric.ball x 1
  have hcov : D ⊆ ⋃ x ∈ Metric.sphere (0 : E n) (Real.sqrt 3), U x := by
    intro p hp
    have hu : ‖p‖ ≤ t := by simpa [Metric.mem_closedBall] using hp.1
    have hl : 1 ≤ ‖p‖ := by simpa [Metric.mem_ball] using hp.2
    have hp' : 0 < ‖p‖ := zero_lt_one.trans_le hl
    let a := Real.sqrt 3 / ‖p‖
    have ha : a * ‖p‖ = Real.sqrt 3 := div_mul_cancel₀ _ hp'.ne'
    refine mem_iUnion₂.mpr ⟨a • p, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (show 0 ≤ a by unfold a; positivity), ha]
    · change dist p (a • p) < 1
      rw [dist_eq_norm, show p - a • p = (1 - a) • p by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, show |1 - a| * ‖p‖ = |(1 - a) * ‖p‖| by
          rw [abs_mul, abs_of_nonneg (norm_nonneg p)], sub_mul, one_mul, ha]
      have h : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
      rw [abs_lt]
      constructor <;> linarith
  obtain ⟨X, hX, hfin, hcover⟩ := hc.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hcov
  refine ⟨hfin.toFinset, fun x hx => ?_, fun p hp => ?_⟩
  · simpa [Metric.mem_sphere] using hX (hfin.mem_toFinset.mp hx)
  by_cases h : p ∈ Metric.ball (0 : E n) 1
  · exact Or.inl (Metric.ball_subset_closedBall h)
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (hcover ⟨hp, h⟩)
  exact Or.inr (mem_iUnion₂.mpr ⟨x, hfin.mem_toFinset.mpr hx, Metric.ball_subset_closedBall hpx⟩)

/-- Transfer a covering fraction to a spherical packing by applying it to
an annulus cover and bounding the missing volume by one unit ball. -/
private theorem spherical_packing [NeZero n] {c t : ℝ} (hc : 0 ≤ c)
    (h : UnitBallCoveringRatio n c) (ht : 0 ≤ t) (ht' : t < 1 + Real.sqrt 3) :
    ∃ Y : Finset (E n), (∀ x ∈ Y, ‖x‖ = Real.sqrt 3) ∧
      (Y : Set (E n)).PairwiseDisjoint (fun x => Metric.closedBall x 1) ∧
      c * t ^ n ≤ c + Y.card := by
  obtain ⟨X, hX, hcover⟩ := annulus_cover (n := n) ht'
  obtain ⟨Y, hY, hd, hv⟩ := h X
  refine ⟨Y, fun x hx => hX x (hY hx), hd, ?_⟩
  let V := volume (Metric.closedBall (0 : E n) 1)
  have hV : ENNReal.ofReal (t ^ n) * V ≤ V + volume (unionClosedBalls X 1) := by
    unfold V
    rw [← volume_closedBall_eq_pow_mul 0 ht]
    exact (measure_mono hcover).trans (measure_union_le _ _)
  rw [volume_unionClosedBalls_pairwiseDisjoint _ hd] at hv
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ c + (Y.card : ℝ))).mp
  apply (ENNReal.mul_le_mul_iff_left (volume_closedBall_one_pos (d := n)).ne'
    volume_closedBall_one_ne_top).mp
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add hc (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    add_mul, mul_assoc]
  have hmul := mul_le_mul_right hV (ENNReal.ofReal c)
  rw [mul_add] at hmul
  exact hmul.trans (add_le_add le_rfl hv)

/-- Add one coordinate to the front of a Euclidean vector. -/
private def liftPoint (a : ℝ) (x : E n) : E (n + 1) :=
  WithLp.toLp 2 (Fin.cons a ⇑x)

private theorem dist_lift_sq (a b : ℝ) (x y : E n) :
    dist (liftPoint a x) (liftPoint b y) ^ 2 = (a - b) ^ 2 + dist x y ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ]
  simp [liftPoint, Real.norm_eq_abs, sq_abs]

private theorem lift_zero : liftPoint 0 (0 : E n) = 0 := by
  ext i
  cases i using Fin.cases <;> simp [liftPoint]

/-- At height one a packing on the radius-`√3` sphere gives disjoint neighbors
touching the unit ball at zero. The opposite pole tests the required dilation. -/
private theorem pole_obstruction {Y : Finset (E n)} (hY : ∀ x ∈ Y, ‖x‖ = Real.sqrt 3)
    (hd : (Y : Set (E n)).PairwiseDisjoint (fun x => Metric.closedBall x 1))
    {m : ℕ} (hm : m ≤ Y.card) {ρ : ℝ} (hρ : NeighborDilation (n + 1) m ρ) :
    Real.sqrt 7 ≤ ρ := by
  classical
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hm
  let X := S.image (liftPoint 1)
  have hinj : Function.Injective (liftPoint (n := n) 1) := by
    intro x y he
    have h := dist_lift_sq 1 1 x y
    rw [he, dist_self] at h
    apply dist_eq_zero.mp
    nlinarith
  have hc : X.card = m := (Finset.card_image_of_injective S hinj).trans hcard
  have hmeet : ∀ x ∈ X, ¬Disjoint (Metric.closedBall (0 : E (n + 1)) 1)
      (Metric.closedBall x 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have h := dist_lift_sq 0 1 (0 : E n) y
    rw [lift_zero, dist_zero_left y, hY y (hS hy), Real.sq_sqrt (by norm_num)] at h
    rw [disjoint_closedBall_one_iff]
    nlinarith
  have hdis : (X : Set (E (n + 1))).PairwiseDisjoint (fun x => Metric.ball x 1) := by
    intro x hx y hy hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have h := (disjoint_closedBall_one_iff p q).mp
      (hd (hS hp) (hS hq) (fun he => hne (congrArg _ he)))
    apply Disjoint.mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    rw [disjoint_closedBall_one_iff]
    nlinarith [dist_lift_sq 1 1 p q, dist_nonneg (x := liftPoint 1 p) (y := liftPoint 1 q)]
  let pole := liftPoint (-1) (0 : E n)
  have hpole : pole ∈ Metric.closedBall 0 1 := by
    have h := dist_lift_sq (-1) 0 (0 : E n) 0
    rw [dist_self, lift_zero] at h
    rw [Metric.mem_closedBall]
    unfold pole
    nlinarith
  obtain ⟨x, hx, hp⟩ := mem_iUnion₂.mp (hρ 0 X hc hmeet hdis hpole)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have h := dist_lift_sq (-1) 1 (0 : E n) y
  rw [dist_zero_left, hY y (hS hy), Real.sq_sqrt (by norm_num)] at h
  apply le_trans _ (Metric.mem_closedBall.mp hp)
  exact (Real.sqrt_le_iff.mpr ⟨dist_nonneg, by unfold pole; linarith⟩)

/-- The dilation in the many-neighbor proposal of Section 6(2) is at least
`√7` for every `m ≤ b^n` in dimension `n+1` for all sufficiently large `n`.
The conclusion is uniform over this range of neighborhood sizes. -/
theorem eventually_neighborDilation_ge_sqrt_seven {b : ℝ} (hb : 1 ≤ b)
    (hbase : b * Real.sqrt (27 / 4) < 1 + Real.sqrt 3) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {ρ : ℝ}, (m : ℝ) ≤ b ^ n →
      NeighborDilation (n + 1) m ρ → Real.sqrt 7 ≤ ρ := by
  let R := Real.sqrt (27 / 4)
  have hR : 1 < R := by unfold R; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hbR : 1 ≤ b * R := one_le_mul_of_one_le_of_one_le hb hR.le
  have hp : 0 < b * R := zero_lt_one.trans_le hbR
  obtain ⟨t, hlt, hgt⟩ := exists_between hbase
  have hg := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hp).mpr hlt)
  filter_upwards [eventually_gt_atTop 0, hg.eventually (eventually_ge_atTop 3)] with n hn hpow
  let : NeZero n := ⟨hn.ne'⟩
  have ht : 3 * (b * R) ^ n ≤ t ^ n := by
    rw [div_pow] at hpow
    exact (le_div_iff₀ (pow_pos hp _)).mp hpow
  have hpos : 0 < 2 * R ^ n := by have : 0 < R := zero_lt_one.trans hR; positivity
  obtain ⟨Y, hY, hd, hc⟩ := spherical_packing (one_div_nonneg.mpr hpos.le)
    (ballCoveringRatio_reflected n).unit (hp.trans hlt).le hgt
  have hcard : b ^ n ≤ (Y.card : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ hpos, mul_add, mul_inv_cancel₀ hpos.ne'] at hc
    apply le_of_mul_le_mul_left _ hpos
    have h₁ := one_le_pow₀ hbR (n := n)
    rw [mul_pow] at ht h₁
    linarith
  intro m ρ hm hρ
  exact pole_obstruction hY hd (by exact_mod_cast hm.trans hcard) hρ

/-- In particular, even allowing `(26/25)^n` neighbors leaves a strict gap
between the required dilation and the reflected-pair exponential base. -/
theorem eventually_neighborDilation_gt_reflected :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {ρ : ℝ}, (m : ℝ) ≤ (26 / 25 : ℝ) ^ n →
      NeighborDilation (n + 1) m ρ → Real.sqrt (27 / 4) < ρ := by
  have hs : Real.sqrt (27 / 4) < 26 / 10 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have ht : 171 / 100 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h : 26 / 25 * Real.sqrt (27 / 4) < 1 + Real.sqrt 3 := by linarith
  filter_upwards [eventually_neighborDilation_ge_sqrt_seven (by norm_num) h] with n hn
  intro m ρ hm hρ
  exact lt_of_lt_of_le (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (hn hm hρ)

end TruthMines.RadoBallCovering
