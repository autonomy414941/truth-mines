import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TruthMines.TetrahedronPackingDensity.WedgeSurfaceLowerBound

/-!
# Local Configurations, Cap Replacement, and Distance-Induction Reductions

This module formalizes the local configuration classes `LocalConfig c nw` (consisting of a
centered tetrahedral wedge `W₀`, `c` cap slots, and `nw` noncentral wedge-or-cap slots with
pairwise disjoint traces on `Metric.ball 0 1`), proves the exact set-theoretic cap-replacement
reduction for wedges whose edge misses the open ball (`1 ≤ wedgeEdgeDist a₁ a₂`), and establishes
both the body-distance prefix reduction and the edge-distance restriction reduction used across
all ten local states `(1, 2)` through `(0, 6)` as well as arbitrary-size finite wedge families.
-/

set_option autoImplicit false

namespace TruthMines.TetrahedronPackingDensity

open MeasureTheory Measure Set Real
open scoped Pointwise

/-! ## Perpendicular Wedge Edge Distance and 2D Normal Decomposition -/

/-- Perpendicular Euclidean distance from the origin to the edge line
`{x : E3 | ⟪x, n₁⟫ = a₁ ∧ ⟪x, n₂⟫ = a₂}` of a tetrahedral wedge (`IsTetrahedralPair n₁ n₂`). -/
noncomputable def wedgeEdgeDist (a₁ a₂ : ℝ) : ℝ :=
  √((9 / 8 : ℝ) * (a₁ ^ 2 + a₂ ^ 2 + (2 / 3 : ℝ) * a₁ * a₂))

lemma wedgeEdgeDist_sq_nonneg (a₁ a₂ : ℝ) :
    0 ≤ (9 / 8 : ℝ) * (a₁ ^ 2 + a₂ ^ 2 + (2 / 3 : ℝ) * a₁ * a₂) := by
  have h : (9 / 8 : ℝ) * (a₁ ^ 2 + a₂ ^ 2 + (2 / 3 : ℝ) * a₁ * a₂) =
      (3 / 4 : ℝ) * (a₁ + a₂) ^ 2 + (3 / 8 : ℝ) * (a₂ - a₁) ^ 2 := by ring
  rw [h]; positivity

lemma wedgeEdgeDist_nonneg (a₁ a₂ : ℝ) : 0 ≤ wedgeEdgeDist a₁ a₂ :=
  Real.sqrt_nonneg _

lemma wedgeEdgeDist_sq (a₁ a₂ : ℝ) :
    wedgeEdgeDist a₁ a₂ ^ 2 = (9 / 8 : ℝ) * (a₁ ^ 2 + a₂ ^ 2 + (2 / 3 : ℝ) * a₁ * a₂) :=
  Real.sq_sqrt (wedgeEdgeDist_sq_nonneg a₁ a₂)

lemma wedgeEdgeDist_div (a₁ a₂ : ℝ) {s : ℝ} (hs : 0 < s) :
    wedgeEdgeDist (a₁ / s) (a₂ / s) = wedgeEdgeDist a₁ a₂ / s := by
  have hnn : 0 ≤ wedgeEdgeDist a₁ a₂ / s := div_nonneg (wedgeEdgeDist_nonneg a₁ a₂) hs.le
  rw [← Real.sqrt_sq hnn, div_pow, wedgeEdgeDist_sq]
  unfold wedgeEdgeDist
  congr 1
  field_simp [hs.ne']

/-- Tangential offset `b₁ = (a₂ + a₁ / 3) / dihedralSigma` along face `n₁` toward the edge. -/
noncomputable def wedgeTangentialOffset (a₁ a₂ : ℝ) : ℝ :=
  (a₂ + (1 / 3 : ℝ) * a₁) / dihedralSigma

lemma dihedralSigma_pos : 0 < dihedralSigma := by
  unfold dihedralSigma; positivity

lemma dihedralSigma_sq : dihedralSigma ^ 2 = 8 / 9 := by
  unfold dihedralSigma
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma sq_add_wedgeTangentialOffset_sq (a₁ a₂ : ℝ) :
    a₁ ^ 2 + wedgeTangentialOffset a₁ a₂ ^ 2 = wedgeEdgeDist a₁ a₂ ^ 2 := by
  rw [wedgeEdgeDist_sq]
  unfold wedgeTangentialOffset
  rw [div_pow, dihedralSigma_sq]
  ring

lemma wedgeEdgeDist_symm (a₁ a₂ : ℝ) :
    wedgeEdgeDist a₁ a₂ = wedgeEdgeDist a₂ a₁ := by
  unfold wedgeEdgeDist; congr 1; ring

/-- Unit vector in `span {n₁, n₂}` orthogonal to `n₁` pointing toward `n₂`. -/
noncomputable def wedgeOrthogVec (n₁ n₂ : E3) : E3 :=
  (1 / dihedralSigma) • (n₂ + (1 / 3 : ℝ) • n₁)

lemma norm_wedgeOrthogVec {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂) :
    ‖wedgeOrthogVec n₁ n₂‖ = 1 := by
  have hσ := dihedralSigma_pos
  have hsq : ‖wedgeOrthogVec n₁ n₂‖ ^ 2 = 1 := by
    unfold wedgeOrthogVec
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      @norm_add_sq_real E3, norm_smul, Real.norm_of_nonneg (by norm_num),
      h.1, h.2.1, inner_smul_right, real_inner_comm, h.2.2,
      one_div_pow, dihedralSigma_sq]
    norm_num
  nlinarith [norm_nonneg (wedgeOrthogVec n₁ n₂)]

lemma inner_wedgeOrthogVec {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂) :
    @inner ℝ E3 _ n₁ (wedgeOrthogVec n₁ n₂) = 0 := by
  unfold wedgeOrthogVec
  rw [inner_smul_right, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, h.1, h.2.2]
  norm_num

lemma inner_n2_eq_ortho {n₁ n₂ : E3} (_h : IsTetrahedralPair n₁ n₂) (x : E3) :
    @inner ℝ E3 _ x n₂ =
      -(1 / 3 : ℝ) * @inner ℝ E3 _ x n₁ + dihedralSigma * @inner ℝ E3 _ x (wedgeOrthogVec n₁ n₂) := by
  have hσ := dihedralSigma_pos
  unfold wedgeOrthogVec
  rw [inner_smul_right, inner_add_right, inner_smul_right]
  field_simp [hσ.ne']
  ring

lemma inner_sq_add_wedgeOrthogVec_sq_le {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂) (x : E3) :
    @inner ℝ E3 _ x n₁ ^ 2 + @inner ℝ E3 _ x (wedgeOrthogVec n₁ n₂) ^ 2 ≤ ‖x‖ ^ 2 := by
  have hv := norm_wedgeOrthogVec h
  have h01 := inner_wedgeOrthogVec h
  have hnorm := norm_sq_eq_orthoCoordEquiv n₁ (wedgeOrthogVec n₁ n₂) h.1 hv h01 x
  rw [orthoCoordEquiv_apply] at hnorm
  dsimp only [] at hnorm
  rw [real_inner_comm n₁ x, real_inner_comm (wedgeOrthogVec n₁ n₂) x]
  nlinarith [sq_nonneg (@inner ℝ E3 _ (crossVec3 n₁ (wedgeOrthogVec n₁ n₂)) x)]

/-- Key hyperplane sign lemma: if `1 ≤ wedgeEdgeDist a₁ a₂` and `x ∈ Metric.ball 0 1` lies on
`{⟪x, n₁⟫ = a₁}`, then `⟪x, n₂⟫ < a₂` when `0 < wedgeTangentialOffset a₁ a₂` and `a₂ < ⟪x, n₂⟫`
when `wedgeTangentialOffset a₁ a₂ < 0`. -/
lemma hyperplane_sign_of_one_le_wedgeEdgeDist {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂)
    {a₁ a₂ : ℝ} (he : 1 ≤ wedgeEdgeDist a₁ a₂)
    {x : E3} (hxB : x ∈ Metric.ball (0 : E3) 1) (hx1 : @inner ℝ E3 _ x n₁ = a₁) :
    (0 < wedgeTangentialOffset a₁ a₂ → @inner ℝ E3 _ x n₂ < a₂) ∧
      (wedgeTangentialOffset a₁ a₂ < 0 → a₂ < @inner ℝ E3 _ x n₂) := by
  rw [Metric.mem_ball, dist_zero_right] at hxB
  have hx_sq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have ht_sq : @inner ℝ E3 _ x (wedgeOrthogVec n₁ n₂) ^ 2 < wedgeTangentialOffset a₁ a₂ ^ 2 := by
    have hle := inner_sq_add_wedgeOrthogVec_sq_le h x
    rw [hx1] at hle
    have he_sq : 1 ≤ a₁ ^ 2 + wedgeTangentialOffset a₁ a₂ ^ 2 := by
      rw [sq_add_wedgeTangentialOffset_sq]; nlinarith [wedgeEdgeDist_nonneg a₁ a₂]
    linarith
  have habs : |@inner ℝ E3 _ x (wedgeOrthogVec n₁ n₂)| < |wedgeTangentialOffset a₁ a₂| := by
    rwa [← sq_lt_sq]
  have hdiff : @inner ℝ E3 _ x n₂ - a₂ =
      dihedralSigma * (@inner ℝ E3 _ x (wedgeOrthogVec n₁ n₂) - wedgeTangentialOffset a₁ a₂) := by
    rw [inner_n2_eq_ortho h x, hx1]
    unfold wedgeTangentialOffset
    have hσ := dihedralSigma_pos
    field_simp [hσ.ne']; ring
  have hσ := dihedralSigma_pos
  constructor
  · intro hb_pos
    rw [abs_of_pos hb_pos] at habs
    have hlt : @inner ℝ E3 _ x (wedgeOrthogVec n₁ n₂) < wedgeTangentialOffset a₁ a₂ :=
      (abs_lt.mp habs).2
    have : @inner ℝ E3 _ x n₂ - a₂ < 0 := by
      rw [hdiff]; exact mul_neg_of_pos_of_neg hσ (by linarith)
    linarith
  · intro hb_neg
    rw [abs_of_neg hb_neg] at habs
    have hgt : wedgeTangentialOffset a₁ a₂ < @inner ℝ E3 _ x (wedgeOrthogVec n₁ n₂) := by
      have := (abs_lt.mp habs).1; linarith
    have : 0 < @inner ℝ E3 _ x n₂ - a₂ := by
      rw [hdiff]; exact mul_pos hσ (by linarith)
    linarith

/-! ## Local Slots, Distances, and Scaling -/

/-- A slot in a local configuration around a centered wedge: empty, an open half-space cap,
or an open tetrahedral wedge. -/
inductive LocalSlot : Type
  | empty : LocalSlot
  | cap (m : E3) (hm : ‖m‖ = 1) (a : ℝ) : LocalSlot
  | wedge (n₁ n₂ : E3) (hpair : IsTetrahedralPair n₁ n₂) (a₁ a₂ : ℝ) : LocalSlot

/-- The open subset of `E3` represented by a `LocalSlot`. -/
def LocalSlot.toSet : LocalSlot → Set E3
  | .empty => ∅
  | .cap m _ a => openHalfSpace m a
  | .wedge n₁ n₂ _ a₁ a₂ => openWedge n₁ n₂ a₁ a₂

/-- True iff the slot is `.empty` or `.cap` (allowed in a cap slot). -/
def LocalSlot.IsCapOrEmpty : LocalSlot → Prop
  | .empty => True
  | .cap _ _ _ => True
  | .wedge _ _ _ _ _ => False

lemma LocalSlot.isOpen (S : LocalSlot) : IsOpen S.toSet := by
  cases S with
  | empty => exact isOpen_empty
  | cap m _ a => exact isOpen_openHalfSpace m a
  | wedge n₁ n₂ _ a₁ a₂ => exact isOpen_openWedge n₁ n₂ a₁ a₂

lemma convex_openHalfSpace (n : E3) (a : ℝ) : Convex ℝ (openHalfSpace n a) := by
  intro x hx y hy u v hu hv huv
  change @inner ℝ E3 _ (u • x + v • y) n < a
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  change @inner ℝ E3 _ x n < a at hx
  change @inner ℝ E3 _ y n < a at hy
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [zero_mul, zero_add] at huv ⊢
    rw [huv, one_mul]; exact hy
  · calc u * @inner ℝ E3 _ x n + v * @inner ℝ E3 _ y n
        < u * a + v * a := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hx hu_pos) (mul_le_mul_of_nonneg_left hy.le hv)
      _ = (u + v) * a := by ring
      _ = a := by rw [huv, one_mul]

lemma convex_openWedge (n₁ n₂ : E3) (a₁ a₂ : ℝ) : Convex ℝ (openWedge n₁ n₂ a₁ a₂) :=
  (convex_openHalfSpace n₁ a₁).inter (convex_openHalfSpace n₂ a₂)

lemma LocalSlot.convex (S : LocalSlot) : Convex ℝ S.toSet := by
  cases S with
  | empty => exact convex_empty
  | cap m _ a => exact convex_openHalfSpace m a
  | wedge n₁ n₂ _ a₁ a₂ => exact convex_openWedge n₁ n₂ a₁ a₂

/-- Rescale a `LocalSlot` from `Metric.ball 0 s` (`s > 0`) to `Metric.ball 0 1` via `y ↦ s • y`. -/
noncomputable def LocalSlot.rescale (s : ℝ) : LocalSlot → LocalSlot
  | .empty => .empty
  | .cap m hm a => .cap m hm (a / s)
  | .wedge n₁ n₂ hp a₁ a₂ => .wedge n₁ n₂ hp (a₁ / s) (a₂ / s)

lemma LocalSlot.isCapOrEmpty_rescale (s : ℝ) {S : LocalSlot} (hS : S.IsCapOrEmpty) :
    (S.rescale s).IsCapOrEmpty := by
  cases S <;> trivial

lemma LocalSlot.mem_rescale_iff {s : ℝ} (hs : 0 < s) (S : LocalSlot) (y : E3) :
    y ∈ (S.rescale s).toSet ↔ s • y ∈ S.toSet := by
  cases S with
  | empty => simp [LocalSlot.rescale, LocalSlot.toSet]
  | cap m _ a =>
      change @inner ℝ E3 _ y m < a / s ↔ @inner ℝ E3 _ (s • y) m < a
      rw [inner_smul_left, conj_trivial, lt_div_iff₀' hs]
  | wedge n₁ n₂ _ a₁ a₂ =>
      change (@inner ℝ E3 _ y n₁ < a₁ / s ∧ @inner ℝ E3 _ y n₂ < a₂ / s) ↔
        (@inner ℝ E3 _ (s • y) n₁ < a₁ ∧ @inner ℝ E3 _ (s • y) n₂ < a₂)
      rw [inner_smul_left, inner_smul_left, conj_trivial, lt_div_iff₀' hs, lt_div_iff₀' hs]

/-- Multiply the plane offsets of a `LocalSlot` by `p` (corresponding to `Metric.ball 0 (1 / p)`). -/
noncomputable def LocalSlot.mulOffset (p : ℝ) : LocalSlot → LocalSlot
  | .empty => .empty
  | .cap m hm a => .cap m hm (p * a)
  | .wedge n₁ n₂ hp a₁ a₂ => .wedge n₁ n₂ hp (p * a₁) (p * a₂)

lemma LocalSlot.rescale_inv_eq_mulOffset {p : ℝ} (_hp : 0 < p) (S : LocalSlot) :
    S.rescale p⁻¹ = S.mulOffset p := by
  cases S with
  | empty => rfl
  | cap m hm a =>
      simp only [LocalSlot.rescale, LocalSlot.mulOffset, div_inv_eq_mul, mul_comm a p]
  | wedge n₁ n₂ hpair a₁ a₂ =>
      simp only [LocalSlot.rescale, LocalSlot.mulOffset, div_inv_eq_mul,
        mul_comm a₁ p, mul_comm a₂ p]

/-! ## Body Distance, Edge Distance, and Local Slot Lower Bounds -/

/-- Body distance of a `LocalSlot` to the origin inside `Metric.ball 0 1`. -/
noncomputable def LocalSlot.bodyDist : LocalSlot → ℝ
  | .empty => 1
  | .cap _ _ a => max (-a) 0
  | .wedge n₁ n₂ _ a₁ a₂ =>
      open Classical in
      if (openWedge n₁ n₂ a₁ a₂ ∩ Metric.ball (0 : E3) 1).Nonempty then
        sInf ((fun x : E3 => ‖x‖) '' (openWedge n₁ n₂ a₁ a₂ ∩ Metric.ball (0 : E3) 1))
      else 1

lemma LocalSlot.bodyDist_nonneg (S : LocalSlot) : 0 ≤ S.bodyDist := by
  cases S with
  | empty => norm_num [LocalSlot.bodyDist]
  | cap _ _ a => exact le_max_right (-a) 0
  | wedge n₁ n₂ _ a₁ a₂ =>
      classical
      dsimp [LocalSlot.bodyDist]
      split_ifs with hne
      · refine Real.sInf_nonneg ?_
        rintro _ ⟨x, _, rfl⟩
        exact norm_nonneg x
      · norm_num

/-- Every `LocalSlot` excluding the origin misses `Metric.ball 0 (min S.bodyDist 1)`. -/
lemma LocalSlot.disjoint_ball_min_bodyDist (S : LocalSlot) (h0 : (0 : E3) ∉ S.toSet) :
    S.toSet ∩ Metric.ball (0 : E3) (min S.bodyDist 1) = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hxS hxB
  rw [Metric.mem_ball, dist_zero_right] at hxB
  cases S with
  | empty => exact hxS
  | cap m hm a =>
      have ha_le : a ≤ 0 := by
        by_contra hgt
        have ha_pos : 0 < a := lt_of_not_ge hgt
        exact h0 (by simp [LocalSlot.toSet, openHalfSpace, ha_pos])
      have hbd : LocalSlot.bodyDist (.cap m hm a) = -a :=
        max_eq_left (by linarith)
      rw [hbd] at hxB
      have hmin : ‖x‖ < -a := lt_of_lt_of_le hxB (min_le_left _ _)
      change @inner ℝ E3 _ x m < a at hxS
      have hcs : -‖x‖ ≤ @inner ℝ E3 _ x m := by
        have h1 := abs_real_inner_le_norm x m
        rw [hm, mul_one] at h1
        exact neg_le_of_abs_le h1
      linarith
  | wedge n₁ n₂ hp a₁ a₂ =>
      have hx1 : ‖x‖ < 1 := lt_of_lt_of_le hxB (min_le_right _ _)
      have hx_mem : x ∈ openWedge n₁ n₂ a₁ a₂ ∩ Metric.ball (0 : E3) 1 :=
        ⟨hxS, by rwa [Metric.mem_ball, dist_zero_right]⟩
      have hne : (openWedge n₁ n₂ a₁ a₂ ∩ Metric.ball (0 : E3) 1).Nonempty := ⟨x, hx_mem⟩
      have hbd_le : LocalSlot.bodyDist (.wedge n₁ n₂ hp a₁ a₂) ≤ ‖x‖ := by
        classical
        dsimp [LocalSlot.bodyDist]
        simp only [hne, ↓reduceIte]
        exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y⟩ ⟨x, hx_mem, rfl⟩
      have hlt : ‖x‖ < LocalSlot.bodyDist (.wedge n₁ n₂ hp a₁ a₂) :=
        lt_of_lt_of_le hxB (min_le_left _ _)
      linarith

private lemma continuousWithinAt_wedgeSurfaceLower_Ici {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ContinuousWithinAt wedgeSurfaceLower (Ici 0) d := by
  let g : ℝ → ℝ := fun r =>
    (Real.arctan √((1 - r ^ 2) / 2) -
      (r / √3) * (Real.pi / 2 - Real.arctan √(2 * r ^ 2 / (3 * (1 - r ^ 2))))) / Real.pi
  have hg_cat : ContinuousAt g d := by
    have h1md : 0 < 1 - d ^ 2 := by nlinarith
    have hden_ne : 3 * (1 - d ^ 2) ≠ 0 := by linarith
    have hc_1mr : ContinuousAt (fun r : ℝ => 1 - r ^ 2) d :=
      continuousAt_const.sub (continuousAt_id.pow 2)
    have hc_arg1 : ContinuousAt (fun r : ℝ => √((1 - r ^ 2) / 2)) d :=
      Real.continuous_sqrt.continuousAt.comp (hc_1mr.div_const 2)
    have hc_arg2 : ContinuousAt (fun r : ℝ => √(2 * r ^ 2 / (3 * (1 - r ^ 2)))) d :=
      Real.continuous_sqrt.continuousAt.comp
        ((continuousAt_const.mul (continuousAt_id.pow 2)).div
          (continuousAt_const.mul hc_1mr) hden_ne)
    exact ((Real.continuous_arctan.continuousAt.comp hc_arg1).sub
      ((continuousAt_id.div_const √3).mul
        (continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp hc_arg2)))).div_const
      Real.pi
  have heq : wedgeSurfaceLower =ᶠ[nhdsWithin d (Ici 0)] g := by
    have hmem : Iio (1 : ℝ) ∈ nhdsWithin d (Ici 0) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hd1)
    filter_upwards [self_mem_nhdsWithin, hmem] with r hr0 hr1
    exact wedgeSurfaceLower_eq_arctan hr0 hr1
  exact hg_cat.continuousWithinAt.congr_of_eventuallyEq heq (wedgeSurfaceLower_eq_arctan hd0 hd1)

/-- Universal surface lower bound `wedgeSurfaceLower S.bodyDist ≤ coneFraction S.toSet` for any
`LocalSlot` excluding the origin. -/
lemma LocalSlot.wedgeSurfaceLower_le_coneFraction (S : LocalSlot) (h0 : (0 : E3) ∉ S.toSet) :
    wedgeSurfaceLower S.bodyDist ≤ coneFraction S.toSet := by
  by_cases hd1 : 1 ≤ S.bodyDist
  · have hzero : wedgeSurfaceLower S.bodyDist = 0 := by
      unfold wedgeSurfaceLower
      have hn : ¬ S.bodyDist ≤ 0 := by linarith
      simp only [hn, hd1, ↓reduceIte]
    rw [hzero]; exact coneFraction_nonneg _
  · have hd_lt1 : S.bodyDist < 1 := lt_of_not_ge hd1
    have hd_nn : 0 ≤ S.bodyDist := S.bodyDist_nonneg
    have hfor_r : ∀ r ∈ Ioo S.bodyDist 1, wedgeSurfaceLower r ≤ coneFraction S.toSet := by
      intro r ⟨hr_gt, hr_lt⟩
      have hr_nn : 0 ≤ r := le_trans hd_nn hr_gt.le
      cases S with
      | empty =>
          dsimp [LocalSlot.bodyDist] at hr_gt; linarith
      | cap m hm a =>
          have ha_le : a ≤ 0 := by
            by_contra hgt
            exact h0 (by simp [LocalSlot.toSet, openHalfSpace, lt_of_not_ge hgt])
          have hbd : LocalSlot.bodyDist (.cap m hm a) = -a := max_eq_left (by linarith)
          rw [hbd] at hr_gt
          let t := (-a + r) / 2
          have ht_pos : 0 < t := by dsimp [t]; linarith
          have ht_lt : t < r := by dsimp [t]; linarith
          have hpB : (-t) • m ∈ Metric.ball (0 : E3) r := by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, hm, mul_one,
              Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
            exact ht_lt
          have hpC : (-t) • m ∈ openHalfSpace m a := by
            change @inner ℝ E3 _ ((-t) • m) m < a
            rw [inner_smul_left, real_inner_self_eq_norm_sq, hm, conj_trivial]
            dsimp [t]; linarith
          exact wedgeSurfaceLower_le_coneFraction_openHalfSpace hm a hr_nn ⟨(-t) • m, hpC, hpB⟩
      | wedge n₁ n₂ hp a₁ a₂ =>
          classical
          have hne : (openWedge n₁ n₂ a₁ a₂ ∩ Metric.ball (0 : E3) 1).Nonempty := by
            by_contra hemp
            have : LocalSlot.bodyDist (.wedge n₁ n₂ hp a₁ a₂) = 1 := by
              dsimp [LocalSlot.bodyDist]; simp [hemp]
            linarith
          have hsInf_lt : sInf ((fun x : E3 => ‖x‖) ''
              (openWedge n₁ n₂ a₁ a₂ ∩ Metric.ball (0 : E3) 1)) < r := by
            dsimp [LocalSlot.bodyDist] at hr_gt
            simpa [hne] using hr_gt
          obtain ⟨_, ⟨p₀, ⟨hpW, _⟩, rfl⟩, hp_lt⟩ :=
            exists_lt_of_csInf_lt (hne.image _) hsInf_lt
          have hpB : p₀ ∈ Metric.ball (0 : E3) r := by
            rwa [Metric.mem_ball, dist_zero_right]
          exact wedgeSurfaceLower_le_coneFraction_openWedge hp a₁ a₂ hr_nn ⟨p₀, hpW, hpB⟩
    have hcwa := continuousWithinAt_wedgeSurfaceLower_Ici hd_nn hd_lt1
    by_contra hlt
    have hgt : 0 < wedgeSurfaceLower S.bodyDist - coneFraction S.toSet := by linarith
    obtain ⟨ε, hε, hball⟩ := Metric.continuousWithinAt_iff.mp hcwa _ hgt
    let δ := min (ε / 2) ((1 - S.bodyDist) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
    have hr_in : S.bodyDist + δ ∈ Ioo S.bodyDist 1 := by
      refine ⟨by linarith, ?_⟩
      have : δ ≤ (1 - S.bodyDist) / 2 := min_le_right _ _
      linarith
    have hr_dist : dist (S.bodyDist + δ) S.bodyDist < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have h1 := hball (le_trans hd_nn hr_in.1.le) hr_dist
    rw [Real.dist_eq, abs_lt] at h1
    have h2 := hfor_r (S.bodyDist + δ) hr_in
    linarith

/-- Cap surface lower bound `capSurfaceLower S.bodyDist ≤ coneFraction S.toSet` for cap-or-empty
slots excluding the origin. -/
lemma LocalSlot.capSurfaceLower_le_coneFraction (S : LocalSlot)
    (hcap : S.IsCapOrEmpty) (h0 : (0 : E3) ∉ S.toSet) :
    capSurfaceLower S.bodyDist ≤ coneFraction S.toSet := by
  cases S with
  | empty =>
      have : capSurfaceLower 1 = 0 := by simp [capSurfaceLower]
      dsimp [LocalSlot.bodyDist, LocalSlot.toSet]; rw [this]; exact coneFraction_nonneg _
  | cap m hm a =>
      have ha_le : a ≤ 0 := by
        by_contra hgt
        exact h0 (by simp [LocalSlot.toSet, openHalfSpace, lt_of_not_ge hgt])
      have hbd : LocalSlot.bodyDist (.cap m hm a) = -a := max_eq_left (by linarith)
      have hset : openHalfSpace m a = openHalfSpace m (-(-a)) := by rw [neg_neg]
      rw [hbd]
      dsimp [LocalSlot.toSet]
      rw [hset, coneFraction_openHalfSpace_neg m hm (by linarith)]
  | wedge _ _ _ _ _ => exact hcap.elim

/-- Cap volume lower bound `capVolumeLower S.bodyDist ≤ ballFraction S.toSet` for cap-or-empty
slots excluding the origin. -/
lemma LocalSlot.capVolumeLower_le_ballFraction (S : LocalSlot)
    (hcap : S.IsCapOrEmpty) (h0 : (0 : E3) ∉ S.toSet) :
    capVolumeLower S.bodyDist ≤ ballFraction S.toSet := by
  cases S with
  | empty =>
      have : capVolumeLower 1 = 0 := by simp [capVolumeLower]
      dsimp [LocalSlot.bodyDist, LocalSlot.toSet]; rw [this]; exact ballFraction_nonneg _
  | cap m hm a =>
      have ha_le : a ≤ 0 := by
        by_contra hgt
        exact h0 (by simp [LocalSlot.toSet, openHalfSpace, lt_of_not_ge hgt])
      have hbd : LocalSlot.bodyDist (.cap m hm a) = -a := max_eq_left (by linarith)
      have hset : openHalfSpace m a = openHalfSpace m (-(-a)) := by rw [neg_neg]
      rw [hbd]
      dsimp [LocalSlot.toSet]
      rw [hset, ballFraction_openHalfSpace_neg m hm (by linarith)]
  | wedge _ _ _ _ _ => exact hcap.elim

/-- Edge distance of a `LocalSlot`: `wedgeEdgeDist a₁ a₂` for a wedge, and `2` (`> 1`) for an
empty or cap slot. -/
noncomputable def LocalSlot.edgeDist : LocalSlot → ℝ
  | .empty => 2
  | .cap _ _ _ => 2
  | .wedge _ _ _ a₁ a₂ => wedgeEdgeDist a₁ a₂

lemma LocalSlot.edgeDist_nonneg (S : LocalSlot) : 0 ≤ S.edgeDist := by
  cases S with
  | empty => norm_num [LocalSlot.edgeDist]
  | cap _ _ _ => norm_num [LocalSlot.edgeDist]
  | wedge _ _ _ a₁ a₂ => exact wedgeEdgeDist_nonneg a₁ a₂

/-! ## `LocalConfig` and Scaling Measure Transfer -/

/-- A valid local configuration in `Metric.ball 0 1` with `1` central tetrahedral wedge,
`c` cap slots, and `nw` noncentral wedge-or-cap slots. -/
structure LocalConfig (c nw : ℕ) where
  n₀₁ : E3
  n₀₂ : E3
  h₀ : IsTetrahedralPair n₀₁ n₀₂
  caps : Fin c → LocalSlot
  hcaps : ∀ i, (caps i).IsCapOrEmpty
  wedges : Fin nw → LocalSlot
  disj_caps_central : ∀ i,
    Disjoint ((caps i).toSet ∩ Metric.ball (0 : E3) 1)
      (openWedge n₀₁ n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1)
  disj_wedges_central : ∀ j,
    Disjoint ((wedges j).toSet ∩ Metric.ball (0 : E3) 1)
      (openWedge n₀₁ n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1)
  disj_caps : Pairwise fun i₁ i₂ =>
    Disjoint ((caps i₁).toSet ∩ Metric.ball (0 : E3) 1)
      ((caps i₂).toSet ∩ Metric.ball (0 : E3) 1)
  disj_wedges : Pairwise fun j₁ j₂ =>
    Disjoint ((wedges j₁).toSet ∩ Metric.ball (0 : E3) 1)
      ((wedges j₂).toSet ∩ Metric.ball (0 : E3) 1)
  disj_cap_wedge : ∀ i j,
    Disjoint ((caps i).toSet ∩ Metric.ball (0 : E3) 1)
      ((wedges j).toSet ∩ Metric.ball (0 : E3) 1)

/-- The uncovered volume fraction of `Metric.ball 0 1` left by `K : LocalConfig c nw`. -/
noncomputable def LocalConfig.uncoveredFraction {c nw : ℕ} (K : LocalConfig c nw) : ℝ :=
  1 - (dihedralAlpha + (∑ i : Fin c, ballFraction (K.caps i).toSet) +
    (∑ j : Fin nw, ballFraction (K.wedges j).toSet))

/-- Predicate asserting that `ρ` is a universal lower bound on the uncovered fraction over all
configurations with `c` cap slots and `w` wedge slots (`w = nw + 1` including `W₀`). -/
def ValidLocalBound (c w : ℕ) (ρ : ℝ) : Prop :=
  ∀ (nw : ℕ), w = nw + 1 → ∀ (K : LocalConfig c nw), ρ ≤ K.uncoveredFraction

/-- Unified indexing of all `1 + c + nw` open sets in `K` (`none` = central wedge, `some (inl i)` =
cap `i`, `some (inr j)` = wedge `j`). -/
def LocalConfig.allSet {c nw : ℕ} (K : LocalConfig c nw) :
    Option (Fin c ⊕ Fin nw) → Set E3
  | none => openWedge K.n₀₁ K.n₀₂ 0 0
  | some (Sum.inl i) => (K.caps i).toSet
  | some (Sum.inr j) => (K.wedges j).toSet

lemma LocalConfig.isOpen_allSet {c nw : ℕ} (K : LocalConfig c nw)
    (idx : Option (Fin c ⊕ Fin nw)) : IsOpen (K.allSet idx) := by
  cases idx with
  | none => exact isOpen_openWedge _ _ _ _
  | some s =>
      cases s with
      | inl i => exact (K.caps i).isOpen
      | inr j => exact (K.wedges j).isOpen

lemma LocalConfig.pairwiseDisjoint_allSet {c nw : ℕ} (K : LocalConfig c nw) :
    (univ : Set (Option (Fin c ⊕ Fin nw))).PairwiseDisjoint
      (fun idx => K.allSet idx ∩ Metric.ball (0 : E3) 1) := by
  intro a _ b _ hab
  cases a with
  | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some s =>
          cases s with
          | inl i => exact (K.disj_caps_central i).symm
          | inr j => exact (K.disj_wedges_central j).symm
  | some sa =>
      cases b with
      | none =>
          cases sa with
          | inl i => exact K.disj_caps_central i
          | inr j => exact K.disj_wedges_central j
      | some sb =>
          cases sa with
          | inl i₁ =>
              cases sb with
              | inl i₂ => exact K.disj_caps fun h => hab (by subst h; rfl)
              | inr j₂ => exact K.disj_cap_wedge i₁ j₂
          | inr j₁ =>
              cases sb with
              | inl i₂ => exact (K.disj_cap_wedge i₂ j₁).symm
              | inr j₂ => exact K.disj_wedges fun h => hab (by subst h; rfl)

lemma LocalConfig.sum_allSet_ballFraction {c nw : ℕ} (K : LocalConfig c nw) :
    (∑ idx : Option (Fin c ⊕ Fin nw), ballFraction (K.allSet idx)) =
      dihedralAlpha + (∑ i : Fin c, ballFraction (K.caps i).toSet) +
        (∑ j : Fin nw, ballFraction (K.wedges j).toSet) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  dsimp [LocalConfig.allSet]
  rw [ballFraction_openWedge_zero K.h₀, add_assoc]

lemma LocalConfig.uncoveredFraction_nonneg {c nw : ℕ} (K : LocalConfig c nw) :
    0 ≤ K.uncoveredFraction := by
  have hle := sum_ballFraction_le_one Finset.univ K.allSet
    (fun idx _ => ((K.isOpen_allSet idx).inter Metric.isOpen_ball).measurableSet)
    (by simpa using K.pairwiseDisjoint_allSet)
  rw [K.sum_allSet_ballFraction] at hle
  unfold LocalConfig.uncoveredFraction
  linarith

lemma LocalConfig.notMem_origin_caps {c nw : ℕ} (K : LocalConfig c nw) (i : Fin c) :
    (0 : E3) ∉ (K.caps i).toSet :=
  notMem_origin_of_disjoint_centralWedge K.h₀ (K.caps i).isOpen (K.disj_caps_central i)

lemma LocalConfig.notMem_origin_wedges {c nw : ℕ} (K : LocalConfig c nw) (j : Fin nw) :
    (0 : E3) ∉ (K.wedges j).toSet :=
  notMem_origin_of_disjoint_centralWedge K.h₀ (K.wedges j).isOpen (K.disj_wedges_central j)

/-- Restrict and rescale `K : LocalConfig c nw` from `Metric.ball 0 s` (`0 < s ≤ 1`) to
`Metric.ball 0 1`. -/
noncomputable def LocalConfig.rescale {c nw : ℕ} (K : LocalConfig c nw)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) : LocalConfig c nw where
  n₀₁ := K.n₀₁
  n₀₂ := K.n₀₂
  h₀ := K.h₀
  caps := fun i => (K.caps i).rescale s
  hcaps := fun i => LocalSlot.isCapOrEmpty_rescale s (K.hcaps i)
  wedges := fun j => (K.wedges j).rescale s
  disj_caps_central := by
    intro i
    rw [Set.disjoint_left]
    rintro y ⟨hyS, hyB⟩ ⟨hyW, _⟩
    rw [LocalSlot.mem_rescale_iff hs0] at hyS
    rw [Metric.mem_ball, dist_zero_right] at hyB
    have hsyB : s • y ∈ Metric.ball (0 : E3) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg y]
    have hsyW : s • y ∈ openWedge K.n₀₁ K.n₀₂ 0 0 :=
      ⟨by change @inner ℝ E3 _ (s • y) K.n₀₁ < 0
          rw [inner_smul_left, conj_trivial]; exact mul_neg_of_pos_of_neg hs0 hyW.1,
       by change @inner ℝ E3 _ (s • y) K.n₀₂ < 0
          rw [inner_smul_left, conj_trivial]; exact mul_neg_of_pos_of_neg hs0 hyW.2⟩
    exact Set.disjoint_left.mp (K.disj_caps_central i) ⟨hyS, hsyB⟩ ⟨hsyW, hsyB⟩
  disj_wedges_central := by
    intro j
    rw [Set.disjoint_left]
    rintro y ⟨hyS, hyB⟩ ⟨hyW, _⟩
    rw [LocalSlot.mem_rescale_iff hs0] at hyS
    rw [Metric.mem_ball, dist_zero_right] at hyB
    have hsyB : s • y ∈ Metric.ball (0 : E3) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg y]
    have hsyW : s • y ∈ openWedge K.n₀₁ K.n₀₂ 0 0 :=
      ⟨by change @inner ℝ E3 _ (s • y) K.n₀₁ < 0
          rw [inner_smul_left, conj_trivial]; exact mul_neg_of_pos_of_neg hs0 hyW.1,
       by change @inner ℝ E3 _ (s • y) K.n₀₂ < 0
          rw [inner_smul_left, conj_trivial]; exact mul_neg_of_pos_of_neg hs0 hyW.2⟩
    exact Set.disjoint_left.mp (K.disj_wedges_central j) ⟨hyS, hsyB⟩ ⟨hsyW, hsyB⟩
  disj_caps := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨hy1, hyB⟩ ⟨hy2, _⟩
    rw [LocalSlot.mem_rescale_iff hs0] at hy1 hy2
    rw [Metric.mem_ball, dist_zero_right] at hyB
    have hsyB : s • y ∈ Metric.ball (0 : E3) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg y]
    exact Set.disjoint_left.mp (K.disj_caps hne) ⟨hy1, hsyB⟩ ⟨hy2, hsyB⟩
  disj_wedges := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨hy1, hyB⟩ ⟨hy2, _⟩
    rw [LocalSlot.mem_rescale_iff hs0] at hy1 hy2
    rw [Metric.mem_ball, dist_zero_right] at hyB
    have hsyB : s • y ∈ Metric.ball (0 : E3) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg y]
    exact Set.disjoint_left.mp (K.disj_wedges hne) ⟨hy1, hsyB⟩ ⟨hy2, hsyB⟩
  disj_cap_wedge := by
    intro i j
    rw [Set.disjoint_left]
    rintro y ⟨hy1, hyB⟩ ⟨hy2, _⟩
    rw [LocalSlot.mem_rescale_iff hs0] at hy1 hy2
    rw [Metric.mem_ball, dist_zero_right] at hyB
    have hsyB : s • y ∈ Metric.ball (0 : E3) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [norm_nonneg y]
    exact Set.disjoint_left.mp (K.disj_cap_wedge i j) ⟨hy1, hsyB⟩ ⟨hy2, hsyB⟩

private lemma finrank_E3 : Module.finrank ℝ E3 = 3 := by
  simp [E3]

private lemma volume_slot_inter_ball_rescale (S : LocalSlot) {s : ℝ} (hs : 0 < s) :
    volume (S.toSet ∩ Metric.ball (0 : E3) s) =
      ENNReal.ofReal (s ^ 3) * volume ((S.rescale s).toSet ∩ Metric.ball (0 : E3) 1) := by
  have himg : S.toSet ∩ Metric.ball (0 : E3) s =
      s • ((S.rescale s).toSet ∩ Metric.ball (0 : E3) 1) := by
    ext x
    constructor
    · rintro ⟨hxS, hxB⟩
      refine ⟨s⁻¹ • x, ⟨?_, ?_⟩, smul_inv_smul₀ hs.ne' x⟩
      · rw [LocalSlot.mem_rescale_iff hs, smul_inv_smul₀ hs.ne']
        exact hxS
      · rw [Metric.mem_ball, dist_zero_right] at hxB ⊢
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
        exact (inv_mul_lt_iff₀ hs).mpr (by linarith)
    · rintro ⟨y, ⟨hyS, hyB⟩, rfl⟩
      rw [LocalSlot.mem_rescale_iff hs] at hyS
      rw [Metric.mem_ball, dist_zero_right] at hyB
      refine ⟨hyS, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
      nlinarith
  rw [himg, Measure.addHaar_smul, finrank_E3, abs_of_pos (pow_pos hs 3)]

/-- Scaling volume transfer: restricting `K` to `Metric.ball 0 s` (`0 < s ≤ 1`) satisfies
`s ^ 3 * (K.rescale hs0 hs1).uncoveredFraction ≤ K.uncoveredFraction`. -/
theorem LocalConfig.rescale_uncoveredFraction_le {c nw : ℕ} (K : LocalConfig c nw)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s ^ 3 * (K.rescale hs0 hs1).uncoveredFraction ≤ K.uncoveredFraction := by
  let Ks := K.rescale hs0 hs1
  let U1 := ⋃ idx : Option (Fin c ⊕ Fin nw), K.allSet idx
  have hU1_m : MeasurableSet (U1 ∩ Metric.ball (0 : E3) 1) :=
    (isOpen_iUnion K.isOpen_allSet).inter Metric.isOpen_ball |>.measurableSet
  have hUs_m : MeasurableSet (U1 ∩ Metric.ball (0 : E3) s) :=
    (isOpen_iUnion K.isOpen_allSet).inter Metric.isOpen_ball |>.measurableSet
  have hdiff_sub : Metric.ball (0 : E3) s \ (U1 ∩ Metric.ball (0 : E3) s) ⊆
      Metric.ball (0 : E3) 1 \ (U1 ∩ Metric.ball (0 : E3) 1) := by
    rintro x ⟨hxBs, hnx⟩
    refine ⟨Metric.ball_subset_ball hs1 hxBs, fun ⟨hxU, _⟩ => hnx ⟨hxU, hxBs⟩⟩
  have hvol_diff :
      volume (Metric.ball (0 : E3) s \ (U1 ∩ Metric.ball (0 : E3) s)) ≤
        volume (Metric.ball (0 : E3) 1 \ (U1 ∩ Metric.ball (0 : E3) 1)) :=
    measure_mono hdiff_sub
  have hB1_fin : volume (Metric.ball (0 : E3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hBs_fin : volume (Metric.ball (0 : E3) s) ≠ ⊤ := measure_ball_lt_top.ne
  have hU1_fin : volume (U1 ∩ Metric.ball (0 : E3) 1) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hUs_fin : volume (U1 ∩ Metric.ball (0 : E3) s) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  rw [measure_sdiff inter_subset_right hUs_m.nullMeasurableSet hUs_fin,
    measure_sdiff inter_subset_right hU1_m.nullMeasurableSet hU1_fin] at hvol_diff
  have hsub_fin : volume (Metric.ball (0 : E3) 1) - volume (U1 ∩ Metric.ball (0 : E3) 1) ≠ ⊤ :=
    (tsub_le_self.trans_lt (lt_top_iff_ne_top.mpr hB1_fin)).ne
  have hto := ENNReal.toReal_mono hsub_fin hvol_diff
  rw [ENNReal.toReal_sub_of_le (measure_mono inter_subset_right) hBs_fin,
    ENNReal.toReal_sub_of_le (measure_mono inter_subset_right) hB1_fin] at hto
  have hsum1 : volume (U1 ∩ Metric.ball (0 : E3) 1) =
      ∑ idx : Option (Fin c ⊕ Fin nw), volume (K.allSet idx ∩ Metric.ball (0 : E3) 1) := by
    have hu : U1 ∩ Metric.ball (0 : E3) 1 =
        ⋃ idx ∈ (Finset.univ : Finset (Option (Fin c ⊕ Fin nw))),
          K.allSet idx ∩ Metric.ball (0 : E3) 1 := by
      ext x; simp [U1]
    rw [hu]
    exact measure_biUnion_finset (by simpa using K.pairwiseDisjoint_allSet)
      fun idx _ => ((K.isOpen_allSet idx).inter Metric.isOpen_ball).measurableSet
  have hpd_s : (univ : Set (Option (Fin c ⊕ Fin nw))).PairwiseDisjoint
      (fun idx => K.allSet idx ∩ Metric.ball (0 : E3) s) := by
    intro a ha b hb hab
    exact (K.pairwiseDisjoint_allSet ha hb hab).mono
      (inter_subset_inter_right _ (Metric.ball_subset_ball hs1))
      (inter_subset_inter_right _ (Metric.ball_subset_ball hs1))
  have hsums : volume (U1 ∩ Metric.ball (0 : E3) s) =
      ∑ idx : Option (Fin c ⊕ Fin nw), volume (K.allSet idx ∩ Metric.ball (0 : E3) s) := by
    have hu : U1 ∩ Metric.ball (0 : E3) s =
        ⋃ idx ∈ (Finset.univ : Finset (Option (Fin c ⊕ Fin nw))),
          K.allSet idx ∩ Metric.ball (0 : E3) s := by
      ext x; simp [U1]
    rw [hu]
    exact measure_biUnion_finset (by simpa using hpd_s)
      fun idx _ => ((K.isOpen_allSet idx).inter Metric.isOpen_ball).measurableSet
  have hterm_s : ∀ idx : Option (Fin c ⊕ Fin nw),
      volume (K.allSet idx ∩ Metric.ball (0 : E3) s) =
        ENNReal.ofReal (s ^ 3) * volume (Ks.allSet idx ∩ Metric.ball (0 : E3) 1) := by
    intro idx
    cases idx with
    | none =>
        dsimp [LocalConfig.allSet, Ks, LocalConfig.rescale]
        have himg : openWedge K.n₀₁ K.n₀₂ 0 0 ∩ Metric.ball (0 : E3) s =
            s • (openWedge K.n₀₁ K.n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1) := by
          ext x
          constructor
          · rintro ⟨hxW, hxB⟩
            refine ⟨s⁻¹ • x, ⟨?_, ?_⟩, smul_inv_smul₀ hs0.ne' x⟩
            · exact ⟨by change @inner ℝ E3 _ (s⁻¹ • x) K.n₀₁ < 0
                        rw [inner_smul_left, conj_trivial]
                        exact mul_neg_of_pos_of_neg (inv_pos.mpr hs0) hxW.1,
                     by change @inner ℝ E3 _ (s⁻¹ • x) K.n₀₂ < 0
                        rw [inner_smul_left, conj_trivial]
                        exact mul_neg_of_pos_of_neg (inv_pos.mpr hs0) hxW.2⟩
            · rw [Metric.mem_ball, dist_zero_right] at hxB ⊢
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
              exact (inv_mul_lt_iff₀ hs0).mpr (by linarith)
          · rintro ⟨y, ⟨hyW, hyB⟩, rfl⟩
            rw [Metric.mem_ball, dist_zero_right] at hyB
            refine ⟨⟨by change @inner ℝ E3 _ (s • y) K.n₀₁ < 0
                        rw [inner_smul_left, conj_trivial]; exact mul_neg_of_pos_of_neg hs0 hyW.1,
                     by change @inner ℝ E3 _ (s • y) K.n₀₂ < 0
                        rw [inner_smul_left, conj_trivial]; exact mul_neg_of_pos_of_neg hs0 hyW.2⟩,
              ?_⟩
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs0.le]
            nlinarith
        rw [himg, Measure.addHaar_smul, finrank_E3, abs_of_pos (pow_pos hs0 3)]
    | some sumIdx =>
        cases sumIdx with
        | inl i => exact volume_slot_inter_ball_rescale (K.caps i) hs0
        | inr j => exact volume_slot_inter_ball_rescale (K.wedges j) hs0
  simp_rw [hterm_s, ← Finset.mul_sum] at hsums
  rw [hsum1, hsums, volume_ball_three 0 hs0.le, volume_unitBall,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum fun idx _ =>
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne,
    ENNReal.toReal_sum fun idx _ =>
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne] at hto
  have hdiv := div_le_div_of_nonneg_right hto (by positivity : (0 : ℝ) ≤ 4 * Real.pi / 3)
  have hlhs : (4 * Real.pi / 3 * s ^ 3 -
      s ^ 3 * ∑ idx : Option (Fin c ⊕ Fin nw),
        (volume (Ks.allSet idx ∩ Metric.ball (0 : E3) 1)).toReal) / (4 * Real.pi / 3) =
      s ^ 3 * Ks.uncoveredFraction := by
    have hsum_bf : (∑ idx : Option (Fin c ⊕ Fin nw),
        (volume (Ks.allSet idx ∩ Metric.ball (0 : E3) 1)).toReal) / (4 * Real.pi / 3) =
        ∑ idx : Option (Fin c ⊕ Fin nw), ballFraction (Ks.allSet idx) := by
      rw [Finset.sum_div]; rfl
    calc (4 * Real.pi / 3 * s ^ 3 -
          s ^ 3 * ∑ idx, (volume (Ks.allSet idx ∩ Metric.ball (0 : E3) 1)).toReal) /
            (4 * Real.pi / 3)
        = s ^ 3 * (1 - (∑ idx, (volume (Ks.allSet idx ∩ Metric.ball (0 : E3) 1)).toReal) /
            (4 * Real.pi / 3)) := by
            field_simp [Real.pi_pos.ne']
      _ = s ^ 3 * Ks.uncoveredFraction := by
            rw [hsum_bf, Ks.sum_allSet_ballFraction]; rfl
  have hrhs : (4 * Real.pi / 3 -
      ∑ idx : Option (Fin c ⊕ Fin nw),
        (volume (K.allSet idx ∩ Metric.ball (0 : E3) 1)).toReal) / (4 * Real.pi / 3) =
      K.uncoveredFraction := by
    have hsum_bf : (∑ idx : Option (Fin c ⊕ Fin nw),
        (volume (K.allSet idx ∩ Metric.ball (0 : E3) 1)).toReal) / (4 * Real.pi / 3) =
        ∑ idx : Option (Fin c ⊕ Fin nw), ballFraction (K.allSet idx) := by
      rw [Finset.sum_div]; rfl
    calc (4 * Real.pi / 3 -
          ∑ idx, (volume (K.allSet idx ∩ Metric.ball (0 : E3) 1)).toReal) /
            (4 * Real.pi / 3)
        = 1 - (∑ idx, (volume (K.allSet idx ∩ Metric.ball (0 : E3) 1)).toReal) /
            (4 * Real.pi / 3) := by
            field_simp [Real.pi_pos.ne']
      _ = K.uncoveredFraction := by
            rw [hsum_bf, K.sum_allSet_ballFraction]; rfl
  rwa [hlhs, hrhs] at hdiv

/-- Rescaled occupied fraction bounds for `p ≥ 1` (used in the two-radius and five-radius tests):
`1 - p ^ 3 * K.uncoveredFraction ≤ V(p) ≤ 1`. -/
theorem LocalConfig.mulOffset_occupied_bounds {c nw : ℕ} (K : LocalConfig c nw)
    {p : ℝ} (hp : 1 ≤ p) :
    let Vp := dihedralAlpha +
      (∑ i : Fin c, ballFraction ((K.caps i).mulOffset p).toSet) +
      (∑ j : Fin nw, ballFraction ((K.wedges j).mulOffset p).toSet)
    1 - p ^ 3 * K.uncoveredFraction ≤ Vp ∧ Vp ≤ 1 := by
  intro Vp
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hs0 : 0 < p⁻¹ := inv_pos.mpr hp_pos
  have hs1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  let Kp := K.rescale hs0 hs1
  have hVp_eq : Vp = 1 - Kp.uncoveredFraction := by
    dsimp [Vp, Kp, LocalConfig.uncoveredFraction, LocalConfig.rescale]
    simp_rw [LocalSlot.rescale_inv_eq_mulOffset hp_pos]
    ring
  rw [hVp_eq]
  refine ⟨?_, by linarith [Kp.uncoveredFraction_nonneg]⟩
  have htr := K.rescale_uncoveredFraction_le hs0 hs1
  have hmul := mul_le_mul_of_nonneg_left htr (pow_nonneg hp_pos.le 3)
  rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 3 hp_pos.ne')] at hmul
  linarith

/-! ## Base Local Bounds `(0, 1)`, `(1, 1)`, `(0, 2)`, `(c + 2, 1)` -/

theorem validLocalBound_0_1 : ValidLocalBound 0 1 (localBoundVal 0 1) := by
  intro nw hnw K
  have hnw0 : nw = 0 := by omega
  subst hnw0
  simp [LocalConfig.uncoveredFraction, localBoundVal]

lemma LocalSlot.ballFraction_le_half_of_disjoint_centralWedge
    {n₁ n₂ : E3} (h₀ : IsTetrahedralPair n₁ n₂) (S : LocalSlot)
    (hdisj : Disjoint (S.toSet ∩ Metric.ball (0 : E3) 1)
      (openWedge n₁ n₂ 0 0 ∩ Metric.ball (0 : E3) 1)) :
    ballFraction S.toSet ≤ 1 / 2 := by
  cases S with
  | empty =>
      have : ballFraction ∅ = 0 := by simp [ballFraction]
      dsimp [LocalSlot.toSet]; rw [this]; norm_num
  | cap m hm a =>
      exact ballFraction_openHalfSpace_le_half_of_disjoint_centralWedge h₀ hm hdisj
  | wedge m₁ m₂ hm a₁ a₂ =>
      exact ballFraction_openWedge_le_half_of_disjoint_centralWedge h₀ hm hdisj

theorem validLocalBound_1_1 : ValidLocalBound 1 1 (localBoundVal 1 1) := by
  intro nw hnw K
  have hnw0 : nw = 0 := by omega
  subst hnw0
  have hcap : ballFraction (K.caps 0).toSet ≤ 1 / 2 :=
    LocalSlot.ballFraction_le_half_of_disjoint_centralWedge K.h₀ (K.caps 0) (K.disj_caps_central 0)
  unfold LocalConfig.uncoveredFraction
  simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, localBoundVal]
  linarith

theorem validLocalBound_0_2 : ValidLocalBound 0 2 (localBoundVal 0 2) := by
  intro nw hnw K
  have hnw1 : nw = 1 := by omega
  subst hnw1
  have hw : ballFraction (K.wedges 0).toSet ≤ 1 / 2 :=
    LocalSlot.ballFraction_le_half_of_disjoint_centralWedge K.h₀ (K.wedges 0)
      (K.disj_wedges_central 0)
  unfold LocalConfig.uncoveredFraction
  simp only [Fin.sum_univ_zero, Fin.sum_univ_one, add_zero, localBoundVal]
  linarith

/-- Sum of `ballFraction` over any pairwise-disjoint finite family of cap-or-empty slots
avoiding a centered tetrahedral wedge is at most `capVolumeLimit`. -/
lemma sum_capOrEmpty_ballFraction_le_capVolumeLimit {ι : Type*} (s : Finset ι)
    {n₁ n₂ : E3} (h₀ : IsTetrahedralPair n₁ n₂) (S : ι → LocalSlot)
    (hcap : ∀ i ∈ s, (S i).IsCapOrEmpty)
    (hdisjW : ∀ i ∈ s, Disjoint ((S i).toSet ∩ Metric.ball (0 : E3) 1)
      (openWedge n₁ n₂ 0 0 ∩ Metric.ball (0 : E3) 1))
    (hpd : (s : Set ι).PairwiseDisjoint (fun i => (S i).toSet ∩ Metric.ball (0 : E3) 1)) :
    (∑ i ∈ s, ballFraction (S i).toSet) ≤ capVolumeLimit := by
  classical
  obtain ⟨u₀, hu₀, _⟩ := exists_unit_orthog n₁ h₀.1
  let isNonemptyCap : ι → Prop := fun i =>
    match S i with
    | .cap _ _ _ => True
    | _ => False
  let s' := s.filter isNonemptyCap
  let mFn : ι → E3 := fun i =>
    match S i with
    | .cap m _ _ => m
    | _ => u₀
  let aFn : ι → ℝ := fun i =>
    match S i with
    | .cap _ _ a => a
    | _ => -2
  have hsum_eq : (∑ i ∈ s, ballFraction (S i).toSet) =
      ∑ i ∈ s', ballFraction (openHalfSpace (mFn i) (aFn i)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hc := hcap i hi
    by_cases hni : isNonemptyCap i
    · rw [ite_eq_left_iff.mpr fun h => (h hni).elim]
      dsimp only [isNonemptyCap] at hni
      dsimp only [mFn, aFn]
      cases hSi : S i with
      | empty => rw [hSi] at hni; exact hni.elim
      | cap m hm a => rfl
      | wedge _ _ _ _ _ => rw [hSi] at hni; exact hni.elim
    · rw [ite_eq_right_iff.mpr fun h => (hni h).elim]
      dsimp only [isNonemptyCap] at hni
      cases hSi : S i with
      | empty => simp [LocalSlot.toSet, ballFraction]
      | cap m hm a => rw [hSi] at hni; exact (hni trivial).elim
      | wedge _ _ _ _ _ => rw [hSi] at hc; exact hc.elim
  rw [hsum_eq]
  refine sum_caps_ballFraction_le_capVolumeLimit s' h₀ mFn aFn ?_ ?_ ?_
  · intro i hi
    have hmem := Finset.mem_filter.mp hi
    dsimp only [isNonemptyCap] at hmem
    dsimp only [mFn]
    cases hSi : S i with
    | empty => rw [hSi] at hmem; exact hmem.2.elim
    | cap m hm a => exact hm
    | wedge _ _ _ _ _ => rw [hSi] at hmem; exact hmem.2.elim
  · intro i hi
    have hmem := Finset.mem_filter.mp hi
    have hd := hdisjW i hmem.1
    dsimp only [isNonemptyCap] at hmem
    dsimp only [mFn, aFn]
    cases hSi : S i with
    | empty => rw [hSi] at hmem; exact hmem.2.elim
    | cap m hm a =>
        rwa [hSi] at hd
    | wedge _ _ _ _ _ => rw [hSi] at hmem; exact hmem.2.elim
  · intro i₁ hi₁ i₂ hi₂ hne
    have hm1 := Finset.mem_filter.mp hi₁
    have hm2 := Finset.mem_filter.mp hi₂
    have hd : Disjoint ((S i₁).toSet ∩ Metric.ball (0 : E3) 1)
        ((S i₂).toSet ∩ Metric.ball (0 : E3) 1) := hpd hm1.1 hm2.1 hne
    have heq1 : openHalfSpace (mFn i₁) (aFn i₁) = (S i₁).toSet := by
      dsimp only [isNonemptyCap] at hm1
      dsimp only [mFn, aFn]
      cases hSi : S i₁ with
      | empty => rw [hSi] at hm1; exact hm1.2.elim
      | cap m hm a => rfl
      | wedge _ _ _ _ _ => rw [hSi] at hm1; exact hm1.2.elim
    have heq2 : openHalfSpace (mFn i₂) (aFn i₂) = (S i₂).toSet := by
      dsimp only [isNonemptyCap] at hm2
      dsimp only [mFn, aFn]
      cases hSi : S i₂ with
      | empty => rw [hSi] at hm2; exact hm2.2.elim
      | cap m hm a => rfl
      | wedge _ _ _ _ _ => rw [hSi] at hm2; exact hm2.2.elim
    change Disjoint (openHalfSpace (mFn i₁) (aFn i₁) ∩ Metric.ball (0 : E3) 1)
      (openHalfSpace (mFn i₂) (aFn i₂) ∩ Metric.ball (0 : E3) 1)
    rwa [heq1, heq2]

theorem validLocalBound_c2_1 (k : ℕ) :
    ValidLocalBound (k + 2) 1 (localBoundVal (k + 2) 1) := by
  intro nw hnw K
  have hnw0 : nw = 0 := by omega
  subst hnw0
  have hle := sum_capOrEmpty_ballFraction_le_capVolumeLimit Finset.univ K.h₀ K.caps
    (fun i _ => K.hcaps i)
    (fun i _ => K.disj_caps_central i)
    (fun _ _ _ _ hne => K.disj_caps hne)
  unfold LocalConfig.uncoveredFraction capVolumeLimit at *
  simp only [Fin.sum_univ_zero, add_zero, localBoundVal]
  linarith

/-! ## Reindexing Finite Partitioned Slot Families into `LocalConfig` -/

/-- Build a `LocalConfig c' nw'` from any finite family `S : α → LocalSlot` partitioned by a
subset `Wset : Finset α` (`Wset.card = nw'`, `(Finset.univ \ Wset).card = c'`) where all slots
outside `Wset` are `.empty` or `.cap`. -/
noncomputable def LocalConfig.ofFinsetPartition {α : Type*} [Fintype α] [DecidableEq α]
    {n₀₁ n₀₂ : E3} (h₀ : IsTetrahedralPair n₀₁ n₀₂)
    (S : α → LocalSlot) (Wset : Finset α)
    {c' nw' : ℕ}
    (hc' : (Finset.univ \ Wset).card = c')
    (hnw' : Wset.card = nw')
    (hcap : ∀ a ∉ Wset, (S a).IsCapOrEmpty)
    (hdisjW : ∀ a, Disjoint ((S a).toSet ∩ Metric.ball (0 : E3) 1)
      (openWedge n₀₁ n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1))
    (hpd : Pairwise fun a₁ a₂ =>
      Disjoint ((S a₁).toSet ∩ Metric.ball (0 : E3) 1)
        ((S a₂).toSet ∩ Metric.ball (0 : E3) 1)) :
    LocalConfig c' nw' :=
  let Cset : Finset α := Finset.univ \ Wset
  let eC : Fin c' ≃ Cset := (Cset.equivFinOfCardEq hc').symm
  let eW : Fin nw' ≃ Wset := (Wset.equivFinOfCardEq hnw').symm
  { n₀₁ := n₀₁
    n₀₂ := n₀₂
    h₀ := h₀
    caps := fun i => S (eC i).1
    hcaps := fun i => hcap (eC i).1 (Finset.mem_sdiff.mp (eC i).2).2
    wedges := fun j => S (eW j).1
    disj_caps_central := fun i => hdisjW (eC i).1
    disj_wedges_central := fun j => hdisjW (eW j).1
    disj_caps := fun _ _ hne => hpd fun h => hne (eC.injective (Subtype.ext h))
    disj_wedges := fun _ _ hne => hpd fun h => hne (eW.injective (Subtype.ext h))
    disj_cap_wedge := fun i j => hpd fun h => by
      have hmW : (eW j).1 ∈ Wset := (eW j).2
      have hmC : (eC i).1 ∉ Wset := (Finset.mem_sdiff.mp (eC i).2).2
      rw [h] at hmC
      exact hmC hmW }

lemma LocalConfig.uncoveredFraction_ofFinsetPartition {α : Type*} [Fintype α] [DecidableEq α]
    {n₀₁ n₀₂ : E3} (h₀ : IsTetrahedralPair n₀₁ n₀₂)
    (S : α → LocalSlot) (Wset : Finset α)
    {c' nw' : ℕ}
    (hc' : (Finset.univ \ Wset).card = c')
    (hnw' : Wset.card = nw')
    (hcap : ∀ a ∉ Wset, (S a).IsCapOrEmpty)
    (hdisjW : ∀ a, Disjoint ((S a).toSet ∩ Metric.ball (0 : E3) 1)
      (openWedge n₀₁ n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1))
    (hpd : Pairwise fun a₁ a₂ =>
      Disjoint ((S a₁).toSet ∩ Metric.ball (0 : E3) 1)
        ((S a₂).toSet ∩ Metric.ball (0 : E3) 1)) :
    (LocalConfig.ofFinsetPartition h₀ S Wset hc' hnw' hcap hdisjW hpd).uncoveredFraction =
      1 - (dihedralAlpha + ∑ a : α, ballFraction (S a).toSet) := by
  let Cset : Finset α := Finset.univ \ Wset
  let eC : Fin c' ≃ Cset := (Cset.equivFinOfCardEq hc').symm
  let eW : Fin nw' ≃ Wset := (Wset.equivFinOfCardEq hnw').symm
  unfold LocalConfig.uncoveredFraction LocalConfig.ofFinsetPartition
  dsimp only []
  have hsumC : (∑ i : Fin c', ballFraction (S (eC i).1).toSet) =
      ∑ a ∈ Cset, ballFraction (S a).toSet := by
    rw [← Finset.sum_coe_sort Cset]
    exact Fintype.sum_equiv eC _ _ fun _ => rfl
  have hsumW : (∑ j : Fin nw', ballFraction (S (eW j).1).toSet) =
      ∑ a ∈ Wset, ballFraction (S a).toSet := by
    rw [← Finset.sum_coe_sort Wset]
    exact Fintype.sum_equiv eW _ _ fun _ => rfl
  rw [hsumC, hsumW, add_assoc]
  have hpart : (∑ a ∈ Cset, ballFraction (S a).toSet) +
      (∑ a ∈ Wset, ballFraction (S a).toSet) =
      ∑ a : α, ballFraction (S a).toSet := by
    dsimp [Cset]
    rw [add_comm, ← Finset.compl_eq_univ_sdiff, Finset.sum_add_sum_compl Wset]
  rw [hpart]

/-! ## Body-Distance Sorting and Prefix Reduction -/

/-- Tagged noncentral slots of `K : LocalConfig c nw`, indexed by `Fin (c + nw)`. -/
def LocalConfig.taggedSlot {c nw : ℕ} (K : LocalConfig c nw) (i : Fin (c + nw)) :
    Bool × LocalSlot :=
  match finSumFinEquiv.symm i with
  | Sum.inl ic => (true, K.caps ic)
  | Sum.inr jw => (false, K.wedges jw)

lemma LocalConfig.taggedSlot_isCapOrEmpty {c nw : ℕ} (K : LocalConfig c nw)
    (i : Fin (c + nw)) (h : (K.taggedSlot i).1 = true) :
    (K.taggedSlot i).2.IsCapOrEmpty := by
  unfold LocalConfig.taggedSlot at h ⊢
  cases hsym : finSumFinEquiv.symm i with
  | inl ic => exact K.hcaps ic
  | inr jw => rw [hsym] at h; cases h

lemma LocalConfig.taggedSlot_disj_central {c nw : ℕ} (K : LocalConfig c nw)
    (i : Fin (c + nw)) :
    Disjoint ((K.taggedSlot i).2.toSet ∩ Metric.ball (0 : E3) 1)
      (openWedge K.n₀₁ K.n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1) := by
  unfold LocalConfig.taggedSlot
  cases finSumFinEquiv.symm i with
  | inl ic => exact K.disj_caps_central ic
  | inr jw => exact K.disj_wedges_central jw

lemma LocalConfig.taggedSlot_notMem_origin {c nw : ℕ} (K : LocalConfig c nw)
    (i : Fin (c + nw)) : (0 : E3) ∉ (K.taggedSlot i).2.toSet :=
  notMem_origin_of_disjoint_centralWedge K.h₀ (K.taggedSlot i).2.isOpen
    (K.taggedSlot_disj_central i)

lemma LocalConfig.taggedSlot_pairwiseDisjoint {c nw : ℕ} (K : LocalConfig c nw) :
    Pairwise fun i₁ i₂ : Fin (c + nw) =>
      Disjoint ((K.taggedSlot i₁).2.toSet ∩ Metric.ball (0 : E3) 1)
        ((K.taggedSlot i₂).2.toSet ∩ Metric.ball (0 : E3) 1) := by
  intro i₁ i₂ hne
  unfold LocalConfig.taggedSlot
  have hne_sum : finSumFinEquiv.symm i₁ ≠ finSumFinEquiv.symm i₂ :=
    fun h => hne (finSumFinEquiv.symm.injective h)
  cases h1 : finSumFinEquiv.symm i₁ with
  | inl ic₁ =>
      cases h2 : finSumFinEquiv.symm i₂ with
      | inl ic₂ =>
          rw [h1, h2] at hne_sum
          exact K.disj_caps fun h => hne_sum (by subst h; rfl)
      | inr jw₂ => exact K.disj_cap_wedge ic₁ jw₂
  | inr jw₁ =>
      cases h2 : finSumFinEquiv.symm i₂ with
      | inl ic₂ => exact (K.disj_cap_wedge ic₂ jw₁).symm
      | inr jw₂ =>
          rw [h1, h2] at hne_sum
          exact K.disj_wedges fun h => hne_sum (by subst h; rfl)

lemma LocalConfig.sum_taggedSlot_ballFraction {c nw : ℕ} (K : LocalConfig c nw) :
    (∑ i : Fin (c + nw), ballFraction (K.taggedSlot i).2.toSet) =
      (∑ ic : Fin c, ballFraction (K.caps ic).toSet) +
        (∑ jw : Fin nw, ballFraction (K.wedges jw).toSet) := by
  rw [← Equiv.sum_comp finSumFinEquiv]
  rw [Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;>
    simp [LocalConfig.taggedSlot]

/-- **Body-Distance Sorted Reduction**: For any `K : LocalConfig c nw`, sorting all `c + nw`
noncentral slots by `bodyDist` produces `isCap : Fin (c + nw) → Bool` and `d : Fin (c + nw) → ℝ`
satisfying the surface sum `≤ 1`, the cap-volume sum `≤ capVolumeLimit`, and every prefix
bound `min (d i) 1 ^ 3 * ρ(c_i, 1 + nw_i) ≤ K.uncoveredFraction`. -/
theorem LocalConfig.exists_sorted_bodyDist_bounds {c nw : ℕ} (K : LocalConfig c nw) :
    ∃ (isCap : Fin (c + nw) → Bool) (d : Fin (c + nw) → ℝ),
      (Finset.univ.filter fun i : Fin (c + nw) => isCap i = true).card = c ∧
      (∀ i, 0 ≤ d i) ∧
      dihedralAlpha +
        (∑ i : Fin (c + nw), if isCap i then capSurfaceLower (d i) else wedgeSurfaceLower (d i)) ≤ 1 ∧
      (∑ i : Fin (c + nw), if isCap i then capVolumeLower (d i) else 0) ≤ capVolumeLimit ∧
      (∀ (i : Fin (c + nw)) (ρ : ℝ),
        let c_i := (Finset.univ.filter fun j : Fin (c + nw) => j.val < i.val ∧ isCap j = true).card
        let nw_i := (Finset.univ.filter fun j : Fin (c + nw) => j.val < i.val ∧ isCap j = false).card
        ValidLocalBound c_i (1 + nw_i) ρ →
          min (d i) 1 ^ 3 * ρ ≤ K.uncoveredFraction) := by
  let rawD : Fin (c + nw) → ℝ := fun i => (K.taggedSlot i).2.bodyDist
  let σ : Equiv.Perm (Fin (c + nw)) := Tuple.sort rawD
  have hmono : Monotone (rawD ∘ σ) := Tuple.monotone_sort rawD
  let isCap : Fin (c + nw) → Bool := fun i => (K.taggedSlot (σ i)).1
  let d : Fin (c + nw) → ℝ := fun i => rawD (σ i)
  refine ⟨isCap, d, ?_, ?_, ?_, ?_, ?_⟩
  · -- Card of {isCap i = true} equals c
    have hbij : (Finset.univ.filter fun i : Fin (c + nw) => isCap i = true).card =
        (Finset.univ.filter fun i : Fin (c + nw) => (K.taggedSlot i).1 = true).card := by
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h; exact σ.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨σ.symm j, by simp [isCap, hj], σ.apply_symm_apply j⟩
    rw [hbij]
    have himg : (Finset.univ.filter fun i : Fin (c + nw) => (K.taggedSlot i).1 = true) =
        Finset.univ.map ⟨fun ic : Fin c => finSumFinEquiv (Sum.inl ic),
          fun _ _ h => Sum.inl.inj (finSumFinEquiv.injective h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi
        unfold LocalConfig.taggedSlot at hi
        cases h : finSumFinEquiv.symm i with
        | inl ic =>
            exact ⟨ic, by change finSumFinEquiv (Sum.inl ic) = i; rw [← h, Equiv.apply_symm_apply]⟩
        | inr jw => rw [h] at hi; simp at hi
      · rintro ⟨ic, rfl⟩
        change (K.taggedSlot (finSumFinEquiv (Sum.inl ic))).1 = true
        simp [LocalConfig.taggedSlot]
    rw [himg, Finset.card_map, Finset.card_fin]
  · intro i; exact (K.taggedSlot (σ i)).2.bodyDist_nonneg
  · -- Surface fraction sum ≤ 1
    let surfIdx : Option (Fin (c + nw)) → Set E3
      | none => openWedge K.n₀₁ K.n₀₂ 0 0
      | some i => (K.taggedSlot (σ i)).2.toSet
    have hsurf_sum : dihedralAlpha +
        (∑ i : Fin (c + nw), coneFraction (K.taggedSlot (σ i)).2.toSet) ≤ 1 := by
      have hle := sum_coneFraction_le_one Finset.univ surfIdx
        (fun idx _ => by
          cases idx with
          | none => exact isOpen_openWedge _ _ _ _
          | some i => exact (K.taggedSlot (σ i)).2.isOpen)
        (fun a _ b _ hab => by
          cases a with
          | none =>
              cases b with
              | none => exact (hab rfl).elim
              | some j => exact (K.taggedSlot_disj_central (σ j)).symm
          | some i =>
              cases b with
              | none => exact K.taggedSlot_disj_central (σ i)
              | some j =>
                  exact K.taggedSlot_pairwiseDisjoint
                    (fun h => hab (congrArg some (σ.injective h))))
      rw [Fintype.sum_option] at hle
      dsimp [surfIdx] at hle
      rwa [coneFraction_openWedge_zero K.h₀] at hle
    have hterm_le : ∀ i : Fin (c + nw),
        (if isCap i then capSurfaceLower (d i) else wedgeSurfaceLower (d i)) ≤
          coneFraction (K.taggedSlot (σ i)).2.toSet := by
      intro i
      by_cases hc : isCap i = true
      · simp only [hc, ↓reduceIte]
        exact (K.taggedSlot (σ i)).2.capSurfaceLower_le_coneFraction
          (K.taggedSlot_isCapOrEmpty (σ i) hc) (K.taggedSlot_notMem_origin (σ i))
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact (K.taggedSlot (σ i)).2.wedgeSurfaceLower_le_coneFraction
          (K.taggedSlot_notMem_origin (σ i))
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm_le i]
  · -- Cap volume fraction sum ≤ capVolumeLimit
    let capSet := Finset.univ.filter fun i : Fin (c + nw) => isCap i = true
    have hsum_eq : (∑ i : Fin (c + nw), if isCap i then capVolumeLower (d i) else 0) =
        ∑ i ∈ capSet, capVolumeLower (d i) := by
      rw [Finset.sum_filter]
    rw [hsum_eq]
    have hle1 : (∑ i ∈ capSet, capVolumeLower (d i)) ≤
        ∑ i ∈ capSet, ballFraction (K.taggedSlot (σ i)).2.toSet :=
      Finset.sum_le_sum fun i hi =>
        (K.taggedSlot (σ i)).2.capVolumeLower_le_ballFraction
          (K.taggedSlot_isCapOrEmpty (σ i) (Finset.mem_filter.mp hi).2)
          (K.taggedSlot_notMem_origin (σ i))
    have hle2 : (∑ i ∈ capSet, ballFraction (K.taggedSlot (σ i)).2.toSet) ≤ capVolumeLimit :=
      sum_capOrEmpty_ballFraction_le_capVolumeLimit capSet K.h₀
        (fun i => (K.taggedSlot (σ i)).2)
        (fun i hi => K.taggedSlot_isCapOrEmpty (σ i) (Finset.mem_filter.mp hi).2)
        (fun i _ => K.taggedSlot_disj_central (σ i))
        (fun _ _ _ _ hne => K.taggedSlot_pairwiseDisjoint fun h => hne (σ.injective h))
    exact le_trans hle1 hle2
  · -- Prefix bound for each i : Fin (c + nw)
    intro i ρ c_i nw_i hvalid
    set s := min (d i) 1
    have hs_nn : 0 ≤ s := le_min ((K.taggedSlot (σ i)).2.bodyDist_nonneg) zero_le_one
    have hs_le1 : s ≤ 1 := min_le_right _ _
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0]; norm_num; exact K.uncoveredFraction_nonneg
    · -- Rescale K to Metric.ball 0 s, and discard all slots j ≥ i (whose intersection with B_s is ∅!)
      let Ks := K.rescale hs_pos hs_le1
      have htr := K.rescale_uncoveredFraction_le hs_pos hs_le1
      let α := {j : Fin (c + nw) // j.val < i.val}
      let slotα : α → LocalSlot := fun j => (K.taggedSlot (σ j.1)).2.rescale s
      let Wset : Finset α := Finset.univ.filter fun j : α => isCap j.1 = false
      have hW_card : Wset.card = nw_i := by
        dsimp [Wset, nw_i]
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨j.2, hj⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨k, hk.1⟩, by simp [hk.2], rfl⟩
      have hC_card : (Finset.univ \ Wset).card = c_i := by
        dsimp [Wset, c_i]
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
            Bool.not_eq_false] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j.2, hj⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
          simp [hk.2]
      have hcapα : ∀ a ∉ Wset, (slotα a).IsCapOrEmpty := by
        intro a ha
        simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.not_eq_false] at ha
        exact LocalSlot.isCapOrEmpty_rescale s (K.taggedSlot_isCapOrEmpty (σ a.1) ha)
      have hdisjWα : ∀ a : α, Disjoint ((slotα a).toSet ∩ Metric.ball (0 : E3) 1)
          (openWedge K.n₀₁ K.n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1) := by
        intro a
        dsimp [slotα, LocalConfig.taggedSlot]
        cases h : finSumFinEquiv.symm (σ a.1) with
        | inl ic =>
            dsimp only []
            exact Ks.disj_caps_central ic
        | inr jw =>
            dsimp only []
            exact Ks.disj_wedges_central jw
      have hpdα : Pairwise fun a₁ a₂ : α =>
          Disjoint ((slotα a₁).toSet ∩ Metric.ball (0 : E3) 1)
            ((slotα a₂).toSet ∩ Metric.ball (0 : E3) 1) := by
        intro a₁ a₂ hne
        have hne_idx : σ a₁.1 ≠ σ a₂.1 := fun h => hne (Subtype.ext (σ.injective h))
        rw [Set.disjoint_left]
        rintro y ⟨hy1, hyB⟩ ⟨hy2, _⟩
        rw [LocalSlot.mem_rescale_iff hs_pos] at hy1 hy2
        rw [Metric.mem_ball, dist_zero_right] at hyB
        have hsyB : s • y ∈ Metric.ball (0 : E3) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
          nlinarith [norm_nonneg y]
        exact Set.disjoint_left.mp (K.taggedSlot_pairwiseDisjoint hne_idx)
          ⟨hy1, hsyB⟩ ⟨hy2, hsyB⟩
      let Ki := LocalConfig.ofFinsetPartition K.h₀ slotα Wset hC_card hW_card hcapα hdisjWα hpdα
      have hKi_ge : ρ ≤ Ki.uncoveredFraction := hvalid nw_i (Nat.add_comm 1 nw_i) Ki
      -- Every slot j with j ≥ i is empty in Metric.ball 0 s, so its rescaled ballFraction is 0!
      have hKi_eq : Ki.uncoveredFraction = Ks.uncoveredFraction := by
        rw [LocalConfig.uncoveredFraction_ofFinsetPartition]
        unfold LocalConfig.uncoveredFraction
        have hKs_sum := Ks.sum_taggedSlot_ballFraction
        have htag_Ks : ∀ j : Fin (c + nw),
            (Ks.taggedSlot j).2 = (K.taggedSlot j).2.rescale s := by
          intro j
          unfold LocalConfig.taggedSlot
          cases finSumFinEquiv.symm j <;> rfl
        rw [add_assoc, ← hKs_sum, ← Equiv.sum_comp σ]
        simp_rw [htag_Ks]
        congr 2
        have htail_zero : ∀ j : Fin (c + nw), i.val ≤ j.val →
            ballFraction ((K.taggedSlot (σ j)).2.rescale s).toSet = 0 := by
          intro j hij
          have hdj : d i ≤ d j := hmono (Fin.le_def.mpr hij)
          have hs_le_min : s ≤ min (d j) 1 := le_min (le_trans (min_le_left _ _) hdj) hs_le1
          have hemp_s : ((K.taggedSlot (σ j)).2.rescale s).toSet ∩ Metric.ball (0 : E3) 1 = ∅ := by
            ext y
            simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
            intro hyS hyB
            rw [LocalSlot.mem_rescale_iff hs_pos] at hyS
            rw [Metric.mem_ball, dist_zero_right] at hyB
            have hsy_B : s • y ∈ Metric.ball (0 : E3) (min (d j) 1) := by
              rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
              exact lt_of_lt_of_le (by nlinarith [norm_nonneg y]) hs_le_min
            have hdisj := (K.taggedSlot (σ j)).2.disjoint_ball_min_bodyDist
              (K.taggedSlot_notMem_origin (σ j))
            exact Set.eq_empty_iff_forall_notMem.mp hdisj (s • y) ⟨hyS, hsy_B⟩
          unfold ballFraction
          rw [hemp_s, measure_empty, ENNReal.toReal_zero, zero_div]
        have hsplit : (∑ j : Fin (c + nw),
            ballFraction ((K.taggedSlot (σ j)).2.rescale s).toSet) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (c + nw) => j.val < i.val),
              ballFraction ((K.taggedSlot (σ j)).2.rescale s).toSet := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hlt : j.val < i.val
          · simp [hlt]
          · simp only [hlt, ↓reduceIte]
            exact htail_zero j (Nat.le_of_not_lt hlt)
        rw [hsplit]
        refine Finset.sum_bij (fun (a : α) _ => a.1) ?_ ?_ ?_ ?_
        · intro a _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact a.2
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hKi_eq] at hKi_ge
      exact le_trans (mul_le_mul_of_nonneg_left hKi_ge (pow_nonneg hs_nn 3)) htr

/-- **First-Five Body-Distance Reduction for Arbitrary Finite Wedge Families**:
For any `K : LocalConfig 0 M` (`5 ≤ M`), sorting all `M` slots by `bodyDist` and taking the
first `5` produces `d : Fin 5 → ℝ` (`0 ≤ d i`) with `dihedralAlpha + ∑ i, wedgeSurfaceLower (d i) ≤ 1`
and `min (d i) 1 ^ 3 * ρ(0, 1 + i.val) ≤ K.uncoveredFraction` for every `i : Fin 5`. -/
theorem LocalConfig.exists_first_five_wedges_bounds {M : ℕ} (hM : 5 ≤ M)
    (K : LocalConfig 0 M) :
    ∃ (d : Fin 5 → ℝ),
      (∀ i, 0 ≤ d i) ∧
      dihedralAlpha + (∑ i : Fin 5, wedgeSurfaceLower (d i)) ≤ 1 ∧
      (∀ (i : Fin 5) (ρ : ℝ),
        ValidLocalBound 0 (1 + i.val) ρ →
          min (d i) 1 ^ 3 * ρ ≤ K.uncoveredFraction) := by
  let rawD : Fin M → ℝ := fun j => (K.wedges j).bodyDist
  let σ : Equiv.Perm (Fin M) := Tuple.sort rawD
  have hmono : Monotone (rawD ∘ σ) := Tuple.monotone_sort rawD
  let emb5 : Fin 5 ↪ Fin M :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hM⟩,
      fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩
  let d : Fin 5 → ℝ := fun i => rawD (σ (emb5 i))
  refine ⟨d, fun i => (K.wedges (σ (emb5 i))).bodyDist_nonneg, ?_, ?_⟩
  · let surfIdx : Option (Fin 5) → Set E3
      | none => openWedge K.n₀₁ K.n₀₂ 0 0
      | some i => (K.wedges (σ (emb5 i))).toSet
    have hsurf_sum : dihedralAlpha +
        (∑ i : Fin 5, coneFraction (K.wedges (σ (emb5 i))).toSet) ≤ 1 := by
      have hle := sum_coneFraction_le_one Finset.univ surfIdx
        (fun idx _ => by
          cases idx with
          | none => exact isOpen_openWedge _ _ _ _
          | some i => exact (K.wedges (σ (emb5 i))).isOpen)
        (fun a _ b _ hab => by
          cases a with
          | none =>
              cases b with
              | none => exact (hab rfl).elim
              | some j => exact (K.disj_wedges_central (σ (emb5 j))).symm
          | some i =>
              cases b with
              | none => exact K.disj_wedges_central (σ (emb5 i))
              | some j =>
                  exact K.disj_wedges fun h =>
                    hab (congrArg some (emb5.injective (σ.injective h))))
      rw [Fintype.sum_option] at hle
      dsimp [surfIdx] at hle
      rwa [coneFraction_openWedge_zero K.h₀] at hle
    have hterm_le : ∀ i : Fin 5,
        wedgeSurfaceLower (d i) ≤ coneFraction (K.wedges (σ (emb5 i))).toSet :=
      fun i => (K.wedges (σ (emb5 i))).wedgeSurfaceLower_le_coneFraction
        (K.notMem_origin_wedges (σ (emb5 i)))
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm_le i]
  · intro i ρ hvalid
    set s := min (d i) 1
    have hs_nn : 0 ≤ s := le_min ((K.wedges (σ (emb5 i))).bodyDist_nonneg) zero_le_one
    have hs_le1 : s ≤ 1 := min_le_right _ _
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0]; norm_num; exact K.uncoveredFraction_nonneg
    · let Ks := K.rescale hs_pos hs_le1
      have htr := K.rescale_uncoveredFraction_le hs_pos hs_le1
      let Ki : LocalConfig 0 i.val :=
        { n₀₁ := K.n₀₁
          n₀₂ := K.n₀₂
          h₀ := K.h₀
          caps := Fin.elim0
          hcaps := fun ic => Fin.elim0 ic
          wedges := fun j => Ks.wedges (σ ⟨j.val, lt_trans j.isLt (lt_of_lt_of_le i.isLt hM)⟩)
          disj_caps_central := fun ic => Fin.elim0 ic
          disj_wedges_central := fun j => Ks.disj_wedges_central _
          disj_caps := fun ic => Fin.elim0 ic
          disj_wedges := fun j₁ j₂ hne => Ks.disj_wedges fun h =>
            hne (Fin.ext (Fin.mk.inj (σ.injective h)))
          disj_cap_wedge := fun ic => Fin.elim0 ic }
      have hKi_ge : ρ ≤ Ki.uncoveredFraction := hvalid i.val (Nat.add_comm 1 i.val) Ki
      have hKi_eq : Ki.uncoveredFraction = Ks.uncoveredFraction := by
        unfold LocalConfig.uncoveredFraction
        simp only [Fin.sum_univ_zero, add_zero]
        dsimp [Ki]
        congr 2
        rw [← Equiv.sum_comp σ]
        have htail_zero : ∀ m : Fin M, i.val ≤ m.val →
            ballFraction (Ks.wedges (σ m)).toSet = 0 := by
          intro m him
          have hdm : d i ≤ rawD (σ m) := hmono (Fin.le_def.mpr him)
          have hs_le_min : s ≤ min (rawD (σ m)) 1 :=
            le_min (le_trans (min_le_left _ _) hdm) hs_le1
          have hemp_s : (Ks.wedges (σ m)).toSet ∩ Metric.ball (0 : E3) 1 = ∅ := by
            ext y
            simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
            intro hyS hyB
            dsimp [Ks, LocalConfig.rescale] at hyS
            rw [LocalSlot.mem_rescale_iff hs_pos] at hyS
            rw [Metric.mem_ball, dist_zero_right] at hyB
            have hsy_B : s • y ∈ Metric.ball (0 : E3) (min (rawD (σ m)) 1) := by
              rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
              exact lt_of_lt_of_le (by nlinarith [norm_nonneg y]) hs_le_min
            have hdisj := (K.wedges (σ m)).disjoint_ball_min_bodyDist
              (K.notMem_origin_wedges (σ m))
            exact Set.eq_empty_iff_forall_notMem.mp hdisj (s • y) ⟨hyS, hsy_B⟩
          unfold ballFraction
          rw [hemp_s, measure_empty, ENNReal.toReal_zero, zero_div]
        have hsplit : (∑ m : Fin M, ballFraction (Ks.wedges (σ m)).toSet) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin M => m.val < i.val),
              ballFraction (Ks.wedges (σ m)).toSet := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hlt : m.val < i.val
          · simp [hlt]
          · simp only [hlt, ↓reduceIte]
            exact htail_zero m (Nat.le_of_not_lt hlt)
        rw [hsplit]
        refine Finset.sum_bij
          (fun (j : Fin i.val) _ => (⟨j.val, lt_trans j.isLt (lt_of_lt_of_le i.isLt hM)⟩ : Fin M))
          ?_ ?_ ?_ ?_
        · intro j _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact j.isLt
        · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact ⟨⟨m.val, hm⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _; rfl
      rw [hKi_eq] at hKi_ge
      exact le_trans (mul_le_mul_of_nonneg_left hKi_ge (pow_nonneg hs_nn 3)) htr

/-! ## Cap Replacement Geometry on `Metric.ball 0 1` for `1 ≤ edgeDist` -/

lemma IsTetrahedralPair.symm {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂) :
    IsTetrahedralPair n₂ n₁ :=
  ⟨h.2.1, h.1, by rw [real_inner_comm]; exact h.2.2⟩

lemma openWedge_symm (n₁ n₂ : E3) (a₁ a₂ : ℝ) :
    openWedge n₁ n₂ a₁ a₂ = openWedge n₂ n₁ a₂ a₁ := by
  ext x; exact and_comm

/-- Oriented data for a middle-region wedge in `Metric.ball 0 1` whose edge misses `Metric.ball 0 1`:
`mNear` (`-1 < aNear ≤ 0`) is the near plane excluding the origin, and `mFar` (`0 < aFar < 1`)
cuts off the opposite far cap `{x | aFar < ⟪x, mFar⟫}`. -/
structure MiddleWedgeData where
  mNear : E3
  mFar : E3
  hpair : IsTetrahedralPair mNear mFar
  aNear : ℝ
  aFar : ℝ
  haNear_gt : -1 < aNear
  haNear_le : aNear ≤ 0
  haFar_pos : 0 < aFar
  haFar_lt : aFar < 1
  he : 1 ≤ wedgeEdgeDist aNear aFar
  hbNear : 0 < wedgeTangentialOffset aNear aFar
  hbFar : 0 < wedgeTangentialOffset aFar aNear

def MiddleWedgeData.wedgeSet (M : MiddleWedgeData) : Set E3 :=
  openWedge M.mNear M.mFar M.aNear M.aFar

def MiddleWedgeData.nearCapSlot (M : MiddleWedgeData) : LocalSlot :=
  .cap M.mNear M.hpair.1 M.aNear

def MiddleWedgeData.farCapSet (M : MiddleWedgeData) : Set E3 :=
  {x : E3 | M.aFar < @inner ℝ E3 _ x M.mFar}

lemma MiddleWedgeData.wedgeSet_sub_nearCap (M : MiddleWedgeData) :
    M.wedgeSet ⊆ M.nearCapSlot.toSet :=
  fun _ hx => hx.1

lemma MiddleWedgeData.farCapSet_nonempty (M : MiddleWedgeData) :
    (M.farCapSet ∩ Metric.ball (0 : E3) 1).Nonempty := by
  let t := (1 + M.aFar) / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith [M.haFar_pos]
  have ht_lt1 : t < 1 := by dsimp [t]; linarith [M.haFar_lt]
  have ht_gt : M.aFar < t := by dsimp [t]; linarith [M.haFar_lt]
  refine ⟨t • M.mFar, ?_, ?_⟩
  · change M.aFar < @inner ℝ E3 _ (t • M.mFar) M.mFar
    rw [inner_smul_left, real_inner_self_eq_norm_sq, M.hpair.2.1, conj_trivial, one_pow, mul_one]
    exact ht_gt
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, M.hpair.2.1, mul_one,
      Real.norm_of_nonneg ht_pos.le]
    exact ht_lt1

private lemma exists_segment_hyperplane_hit {p q n : E3} {c : ℝ}
    (hpB : p ∈ Metric.ball (0 : E3) 1) (hqB : q ∈ Metric.ball (0 : E3) 1)
    (hp : @inner ℝ E3 _ p n < c) (hq : c ≤ @inner ℝ E3 _ q n) :
    ∃ y ∈ Metric.ball (0 : E3) 1,
      @inner ℝ E3 _ y n = c ∧
      (∀ (m : E3) (d : ℝ), d ≤ @inner ℝ E3 _ p m → d ≤ @inner ℝ E3 _ q m → d ≤ @inner ℝ E3 _ y m) ∧
      (∀ (m : E3) (d : ℝ), @inner ℝ E3 _ p m ≤ d → @inner ℝ E3 _ q m < d → @inner ℝ E3 _ y m < d) ∧
      (∀ {U : Set E3}, Convex ℝ U → p ∈ U → q ∈ U → y ∈ U) := by
  let d₁ := c - @inner ℝ E3 _ p n
  let d₂ := @inner ℝ E3 _ q n - c
  have hd₁ : 0 < d₁ := by dsimp [d₁]; linarith
  have hd₂ : 0 ≤ d₂ := by dsimp [d₂]; linarith
  have hden : 0 < d₁ + d₂ := by linarith
  let u := d₂ / (d₁ + d₂)
  let v := d₁ / (d₁ + d₂)
  have hu : 0 ≤ u := div_nonneg hd₂ hden.le
  have hv : 0 < v := div_pos hd₁ hden
  have huv : u + v = 1 := by dsimp [u, v]; field_simp [hden.ne']; ring
  let y := u • p + v • q
  have hyB : y ∈ Metric.ball (0 : E3) 1 := (convex_ball (0 : E3) 1) hpB hqB hu hv.le huv
  refine ⟨y, hyB, ?_, ?_, ?_, fun hU hpU hqU => hU hpU hqU hu hv.le huv⟩
  · dsimp [y, u, v, d₁, d₂]
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    field_simp [hden.ne']; ring
  · intro m d hpm hqm
    dsimp [y]
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    calc d = (u + v) * d := by rw [huv, one_mul]
      _ = u * d + v * d := by ring
      _ ≤ u * @inner ℝ E3 _ p m + v * @inner ℝ E3 _ q m :=
          add_le_add (mul_le_mul_of_nonneg_left hpm hu) (mul_le_mul_of_nonneg_left hqm hv.le)
  · intro m d hpm hqm
    dsimp [y]
    rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
    calc u * @inner ℝ E3 _ p m + v * @inner ℝ E3 _ q m
        < u * d + v * d :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hpm hu)
            (mul_lt_mul_of_pos_left hqm hv)
      _ = (u + v) * d := by ring
      _ = d := by rw [huv, one_mul]

lemma MiddleWedgeData.farCapSet_sub_nearCap (M : MiddleWedgeData) :
    M.farCapSet ∩ Metric.ball (0 : E3) 1 ⊆ M.nearCapSlot.toSet ∩ Metric.ball (0 : E3) 1 := by
  rintro x ⟨hxF, hxB⟩
  refine ⟨?_, hxB⟩
  change @inner ℝ E3 _ x M.mNear < M.aNear
  change M.aFar < @inner ℝ E3 _ x M.mFar at hxF
  by_contra hge
  have hxNear : M.aNear ≤ @inner ℝ E3 _ x M.mNear := le_of_not_gt hge
  let p := M.aFar • M.mFar
  have hpB : p ∈ Metric.ball (0 : E3) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, M.hpair.2.1, mul_one,
      Real.norm_of_nonneg M.haFar_pos.le]
    exact M.haFar_lt
  have hpFar : @inner ℝ E3 _ p M.mFar = M.aFar := by
    dsimp [p]
    rw [inner_smul_left, real_inner_self_eq_norm_sq, M.hpair.2.1, conj_trivial, one_pow, mul_one]
  have he_symm : 1 ≤ wedgeEdgeDist M.aFar M.aNear := by
    rw [wedgeEdgeDist_symm]; exact M.he
  have hpNear : @inner ℝ E3 _ p M.mNear < M.aNear :=
    (hyperplane_sign_of_one_le_wedgeEdgeDist M.hpair.symm he_symm hpB hpFar).1 M.hbFar
  obtain ⟨y, hyB, hyNear, hyFar_ge, _, _⟩ :=
    exists_segment_hyperplane_hit hpB hxB hpNear hxNear
  have hyFar_lt : @inner ℝ E3 _ y M.mFar < M.aFar :=
    (hyperplane_sign_of_one_le_wedgeEdgeDist M.hpair M.he hyB hyNear).1 M.hbNear
  have hyFar_ge' : M.aFar ≤ @inner ℝ E3 _ y M.mFar :=
    hyFar_ge M.mFar M.aFar hpFar.ge hxF.le
  linarith

lemma MiddleWedgeData.nearCap_disj_centralWedge (M : MiddleWedgeData)
    {n₀₁ n₀₂ : E3}
    (hdisj : Disjoint (M.wedgeSet ∩ Metric.ball (0 : E3) 1)
      (openWedge n₀₁ n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1)) :
    Disjoint (M.nearCapSlot.toSet ∩ Metric.ball (0 : E3) 1)
      (openWedge n₀₁ n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1) := by
  rw [Set.disjoint_left]
  rintro y ⟨hyNear, hyB⟩ ⟨hyW₀, _⟩
  by_cases hyFar : @inner ℝ E3 _ y M.mFar < M.aFar
  · exact Set.disjoint_left.mp hdisj ⟨⟨hyNear, hyFar⟩, hyB⟩ ⟨hyW₀, hyB⟩
  · have hyFar_ge : M.aFar ≤ @inner ℝ E3 _ y M.mFar := le_of_not_gt hyFar
    have hyFar_pos : 0 < @inner ℝ E3 _ y M.mFar := lt_of_lt_of_le M.haFar_pos hyFar_ge
    let t := M.aFar / @inner ℝ E3 _ y M.mFar
    have ht_pos : 0 < t := div_pos M.haFar_pos hyFar_pos
    have ht_le1 : t ≤ 1 := (div_le_one hyFar_pos).mpr hyFar_ge
    let z := t • y
    have hzB : z ∈ Metric.ball (0 : E3) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hyB ⊢
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) ht_le1) hyB
    have hzW₀ : z ∈ openWedge n₀₁ n₀₂ 0 0 :=
      ⟨by change @inner ℝ E3 _ (t • y) n₀₁ < 0
          rw [inner_smul_left, conj_trivial]; exact mul_neg_of_pos_of_neg ht_pos hyW₀.1,
       by change @inner ℝ E3 _ (t • y) n₀₂ < 0
          rw [inner_smul_left, conj_trivial]; exact mul_neg_of_pos_of_neg ht_pos hyW₀.2⟩
    have hzFar : @inner ℝ E3 _ z M.mFar = M.aFar := by
      dsimp [z, t]
      rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hyFar_pos.ne']
    have he_symm : 1 ≤ wedgeEdgeDist M.aFar M.aNear := by
      rw [wedgeEdgeDist_symm]; exact M.he
    have hzNear : @inner ℝ E3 _ z M.mNear < M.aNear :=
      (hyperplane_sign_of_one_le_wedgeEdgeDist M.hpair.symm he_symm hzB hzFar).1 M.hbFar
    have hOpen : IsOpen (openHalfSpace M.mNear M.aNear ∩ openWedge n₀₁ n₀₂ 0 0 ∩
        Metric.ball (0 : E3) 1) :=
      ((isOpen_openHalfSpace _ _).inter (isOpen_openWedge _ _ _ _)).inter Metric.isOpen_ball
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hOpen z ⟨⟨hzNear, hzW₀⟩, hzB⟩
    let z' := z - (ε / 2) • M.mFar
    have hz'_mem : z' ∈ openHalfSpace M.mNear M.aNear ∩ openWedge n₀₁ n₀₂ 0 0 ∩
        Metric.ball (0 : E3) 1 := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : z' - z = -((ε / 2) • M.mFar) := by dsimp [z']; abel
      rw [hdiff, norm_neg, norm_smul, M.hpair.2.1, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hz'_Far : @inner ℝ E3 _ z' M.mFar < M.aFar := by
      dsimp only [z']
      rw [inner_sub_left, hzFar, inner_smul_left, real_inner_self_eq_norm_sq, M.hpair.2.1,
        conj_trivial, one_pow, mul_one]
      linarith
    exact Set.disjoint_left.mp hdisj
      ⟨⟨hz'_mem.1.1, hz'_Far⟩, hz'_mem.2⟩ ⟨hz'_mem.1.2, hz'_mem.2⟩

/-- Dichotomy for any open convex `U` disjoint from `M.wedgeSet ∩ B₁`:
- if `U ∩ B₁` misses `M.farCapSet ∩ B₁`, then `U ∩ B₁` is disjoint from `M.nearCapSlot.toSet ∩ B₁`;
- if `U ∩ B₁` meets `M.farCapSet ∩ B₁`, then `U ∩ B₁ ⊆ M.farCapSet ∩ B₁`. -/
lemma MiddleWedgeData.open_convex_dichotomy (M : MiddleWedgeData)
    {U : Set E3} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hdisj : Disjoint (U ∩ Metric.ball (0 : E3) 1) (M.wedgeSet ∩ Metric.ball (0 : E3) 1)) :
    (Disjoint (U ∩ Metric.ball (0 : E3) 1) (M.farCapSet ∩ Metric.ball (0 : E3) 1) →
      Disjoint (U ∩ Metric.ball (0 : E3) 1) (M.nearCapSlot.toSet ∩ Metric.ball (0 : E3) 1)) ∧
    (((U ∩ Metric.ball (0 : E3) 1) ∩ (M.farCapSet ∩ Metric.ball (0 : E3) 1)).Nonempty →
      U ∩ Metric.ball (0 : E3) 1 ⊆ M.farCapSet ∩ Metric.ball (0 : E3) 1) := by
  constructor
  · intro hdisjF
    rw [Set.disjoint_left]
    rintro x ⟨hxU, hxB⟩ ⟨hxNear, _⟩
    by_cases hxlt : @inner ℝ E3 _ x M.mFar < M.aFar
    · exact Set.disjoint_left.mp hdisj ⟨hxU, hxB⟩ ⟨⟨hxNear, hxlt⟩, hxB⟩
    · by_cases hxgt : M.aFar < @inner ℝ E3 _ x M.mFar
      · exact Set.disjoint_left.mp hdisjF ⟨hxU, hxB⟩ ⟨hxgt, hxB⟩
      · have hxeq : @inner ℝ E3 _ x M.mFar = M.aFar := le_antisymm (le_of_not_gt hxgt) (le_of_not_gt hxlt)
        have hOpen : IsOpen (U ∩ M.nearCapSlot.toSet ∩ Metric.ball (0 : E3) 1) :=
          (hUo.inter M.nearCapSlot.isOpen).inter Metric.isOpen_ball
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hOpen x ⟨⟨hxU, hxNear⟩, hxB⟩
        let x' := x - (ε / 2) • M.mFar
        have hx'_mem : x' ∈ U ∩ M.nearCapSlot.toSet ∩ Metric.ball (0 : E3) 1 := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : x' - x = -((ε / 2) • M.mFar) := by dsimp [x']; abel
          rw [hdiff, norm_neg, norm_smul, M.hpair.2.1, mul_one,
            Real.norm_of_nonneg (by positivity)]
          linarith
        have hx'_Far : @inner ℝ E3 _ x' M.mFar < M.aFar := by
          dsimp [x']
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, M.hpair.2.1,
            conj_trivial, one_pow, mul_one, hxeq]
          linarith
        exact Set.disjoint_left.mp hdisj
          ⟨hx'_mem.1.1, hx'_mem.2⟩ ⟨⟨hx'_mem.1.2, hx'_Far⟩, hx'_mem.2⟩
  · rintro ⟨u, ⟨huU, huB⟩, ⟨huF, _⟩⟩ v ⟨hvU, hvB⟩
    refine ⟨?_, hvB⟩
    change M.aFar < @inner ℝ E3 _ v M.mFar
    change M.aFar < @inner ℝ E3 _ u M.mFar at huF
    by_contra hle
    have hv_le : @inner ℝ E3 _ v M.mFar ≤ M.aFar := le_of_not_gt hle
    obtain ⟨δ, hδ_pos, hv_ball⟩ :=
      Metric.isOpen_iff.mp (hUo.inter Metric.isOpen_ball) v ⟨hvU, hvB⟩
    let v' := v - (δ / 2) • M.mFar
    have hv'_mem : v' ∈ U ∩ Metric.ball (0 : E3) 1 := by
      apply hv_ball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : v' - v = -((δ / 2) • M.mFar) := by dsimp [v']; abel
      rw [hdiff, norm_neg, norm_smul, M.hpair.2.1, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hv'_lt : @inner ℝ E3 _ v' M.mFar < M.aFar := by
      dsimp [v']
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, M.hpair.2.1,
        conj_trivial, one_pow, mul_one]
      linarith
    obtain ⟨y, hyB, hyFar, _, _, hyU_fn⟩ :=
      exists_segment_hyperplane_hit hv'_mem.2 huB hv'_lt huF.le
    have hyU : y ∈ U := hyU_fn hUc hv'_mem.1 huU
    have he_symm : 1 ≤ wedgeEdgeDist M.aFar M.aNear := by
      rw [wedgeEdgeDist_symm]; exact M.he
    have hyNear : @inner ℝ E3 _ y M.mNear < M.aNear :=
      (hyperplane_sign_of_one_le_wedgeEdgeDist M.hpair.symm he_symm hyB hyFar).1 M.hbFar
    have hOpen : IsOpen (U ∩ openHalfSpace M.mNear M.aNear ∩ Metric.ball (0 : E3) 1) :=
      (hUo.inter (isOpen_openHalfSpace _ _)).inter Metric.isOpen_ball
    obtain ⟨ε, hε_pos, hy_ball⟩ := Metric.isOpen_iff.mp hOpen y ⟨⟨hyU, hyNear⟩, hyB⟩
    let y' := y - (ε / 2) • M.mFar
    have hy'_mem : y' ∈ U ∩ openHalfSpace M.mNear M.aNear ∩ Metric.ball (0 : E3) 1 := by
      apply hy_ball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : y' - y = -((ε / 2) • M.mFar) := by dsimp [y']; abel
      rw [hdiff, norm_neg, norm_smul, M.hpair.2.1, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hy'_Far : @inner ℝ E3 _ y' M.mFar < M.aFar := by
      dsimp [y']
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, M.hpair.2.1,
        conj_trivial, one_pow, mul_one, hyFar]
      linarith
    exact Set.disjoint_left.mp hdisj
      ⟨hy'_mem.1.1, hy'_mem.2⟩ ⟨⟨hy'_mem.1.2, hy'_Far⟩, hy'_mem.2⟩

/-- Strict nesting of two overlapping middle-region far caps: if `(F₁ ∩ B₁) ∩ (F₂ ∩ B₁)` is
nonempty and `W₁ ∩ B₁`, `W₂ ∩ B₁` are disjoint, then one far cap strictly contains the other
on `B₁`. -/
lemma MiddleWedgeData.farCap_strict_nesting (M₁ M₂ : MiddleWedgeData)
    (hdisj : Disjoint (M₁.wedgeSet ∩ Metric.ball (0 : E3) 1)
      (M₂.wedgeSet ∩ Metric.ball (0 : E3) 1))
    (hover : ((M₁.farCapSet ∩ Metric.ball (0 : E3) 1) ∩
      (M₂.farCapSet ∩ Metric.ball (0 : E3) 1)).Nonempty) :
    (M₂.farCapSet ∩ Metric.ball (0 : E3) 1 ⊆ M₁.farCapSet ∩ Metric.ball (0 : E3) 1 ∧
      ¬ (M₁.farCapSet ∩ Metric.ball (0 : E3) 1 ⊆ M₂.farCapSet ∩ Metric.ball (0 : E3) 1)) ∨
    (M₁.farCapSet ∩ Metric.ball (0 : E3) 1 ⊆ M₂.farCapSet ∩ Metric.ball (0 : E3) 1 ∧
      ¬ (M₂.farCapSet ∩ Metric.ball (0 : E3) 1 ⊆ M₁.farCapSet ∩ Metric.ball (0 : E3) 1)) := by
  rcases hover with ⟨y, ⟨hyF₁, hyB⟩, ⟨hyF₂, _⟩⟩
  change M₁.aFar < @inner ℝ E3 _ y M₁.mFar at hyF₁
  change M₂.aFar < @inner ℝ E3 _ y M₂.mFar at hyF₂
  have hy₁_pos : 0 < @inner ℝ E3 _ y M₁.mFar := lt_trans M₁.haFar_pos hyF₁
  have hy₂_pos : 0 < @inner ℝ E3 _ y M₂.mFar := lt_trans M₂.haFar_pos hyF₂
  let t₁ := M₁.aFar / @inner ℝ E3 _ y M₁.mFar
  let t₂ := M₂.aFar / @inner ℝ E3 _ y M₂.mFar
  have ht₁_pos : 0 < t₁ := div_pos M₁.haFar_pos hy₁_pos
  have ht₁_lt1 : t₁ < 1 := (div_lt_one hy₁_pos).mpr hyF₁
  have ht₂_pos : 0 < t₂ := div_pos M₂.haFar_pos hy₂_pos
  have ht₂_lt1 : t₂ < 1 := (div_lt_one hy₂_pos).mpr hyF₂
  -- Helper: if t₁ < t₂, then F₂ ∩ B₁ ⊂ F₁ ∩ B₁
  have haux : ∀ (A B : MiddleWedgeData),
      Disjoint (A.wedgeSet ∩ Metric.ball (0 : E3) 1) (B.wedgeSet ∩ Metric.ball (0 : E3) 1) →
      A.aFar < @inner ℝ E3 _ y A.mFar →
      B.aFar < @inner ℝ E3 _ y B.mFar →
      A.aFar / @inner ℝ E3 _ y A.mFar < B.aFar / @inner ℝ E3 _ y B.mFar →
      B.farCapSet ∩ Metric.ball (0 : E3) 1 ⊆ A.farCapSet ∩ Metric.ball (0 : E3) 1 ∧
        ¬ (A.farCapSet ∩ Metric.ball (0 : E3) 1 ⊆ B.farCapSet ∩ Metric.ball (0 : E3) 1) := by
    intro A B hAB hyA hyB_far hlt_t
    have hyA_pos : 0 < @inner ℝ E3 _ y A.mFar := lt_trans A.haFar_pos hyA
    have hyB_pos : 0 < @inner ℝ E3 _ y B.mFar := lt_trans B.haFar_pos hyB_far
    let sA := A.aFar / @inner ℝ E3 _ y A.mFar
    let sB := B.aFar / @inner ℝ E3 _ y B.mFar
    have hsB_pos : 0 < sB := div_pos B.haFar_pos hyB_pos
    have hsB_lt1 : sB < 1 := (div_lt_one hyB_pos).mpr hyB_far
    let zB := sB • y
    have hzB_ball : zB ∈ Metric.ball (0 : E3) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hyB ⊢
      rw [norm_smul, Real.norm_of_nonneg hsB_pos.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) hsB_lt1.le) hyB
    have hzB_far : @inner ℝ E3 _ zB B.mFar = B.aFar := by
      dsimp [zB, sB]; rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hyB_pos.ne']
    have heB_symm : 1 ≤ wedgeEdgeDist B.aFar B.aNear := by
      rw [wedgeEdgeDist_symm]; exact B.he
    have hzB_near : @inner ℝ E3 _ zB B.mNear < B.aNear :=
      (hyperplane_sign_of_one_le_wedgeEdgeDist B.hpair.symm heB_symm hzB_ball hzB_far).1 B.hbFar
    have hcont : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
    have hopen_t : IsOpen ((fun t : ℝ => t • y) ⁻¹'
        (openHalfSpace B.mNear B.aNear ∩ Metric.ball (0 : E3) 1)) :=
      ((isOpen_openHalfSpace _ _).inter Metric.isOpen_ball).preimage hcont
    obtain ⟨ε, hε_pos, ht_ball⟩ := Metric.isOpen_iff.mp hopen_t sB ⟨hzB_near, hzB_ball⟩
    let t' := max ((sA + sB) / 2) (sB - ε / 2)
    have ht'_gt_sA : sA < t' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht'_lt_sB : t' < sB := max_lt (by linarith) (by linarith)
    have ht'_pos : 0 < t' := lt_trans (div_pos A.haFar_pos hyA_pos) ht'_gt_sA
    have ht'_in : t' • y ∈ openHalfSpace B.mNear B.aNear ∩ Metric.ball (0 : E3) 1 := by
      apply ht_ball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [t']; linarith [le_max_right ((sA + sB) / 2) (sB - ε / 2)],
             by linarith⟩
    have ht'_WB : t' • y ∈ B.wedgeSet ∩ Metric.ball (0 : E3) 1 := by
      refine ⟨⟨ht'_in.1, ?_⟩, ht'_in.2⟩
      change @inner ℝ E3 _ (t' • y) B.mFar < B.aFar
      rw [inner_smul_left, conj_trivial]
      exact (lt_div_iff₀ hyB_pos).mp ht'_lt_sB
    have ht'_FA : t' • y ∈ A.farCapSet ∩ Metric.ball (0 : E3) 1 := by
      refine ⟨?_, ht'_in.2⟩
      change A.aFar < @inner ℝ E3 _ (t' • y) A.mFar
      rw [inner_smul_left, conj_trivial]
      exact (div_lt_iff₀ hyA_pos).mp ht'_gt_sA
    -- B.wedgeSet ∩ B₁ meets A.farCapSet ∩ B₁, so B.wedgeSet ∩ B₁ ⊆ A.farCapSet ∩ B₁!
    have hWB_sub_FA : B.wedgeSet ∩ Metric.ball (0 : E3) 1 ⊆
        A.farCapSet ∩ Metric.ball (0 : E3) 1 :=
      (A.open_convex_dichotomy (isOpen_openWedge _ _ _ _) (convex_openWedge _ _ _ _)
        hAB.symm).2 ⟨t' • y, ht'_WB, ht'_FA⟩
    refine ⟨?_, ?_⟩
    · -- Now show B.farCapSet ∩ B₁ ⊆ A.farCapSet ∩ B₁
      rintro w ⟨hwFB, hwB⟩
      refine ⟨?_, hwB⟩
      change B.aFar < @inner ℝ E3 _ w B.mFar at hwFB
      have hwB_pos : 0 < @inner ℝ E3 _ w B.mFar := lt_trans B.haFar_pos hwFB
      let sw := B.aFar / @inner ℝ E3 _ w B.mFar
      have hsw_pos : 0 < sw := div_pos B.haFar_pos hwB_pos
      have hsw_lt1 : sw < 1 := (div_lt_one hwB_pos).mpr hwFB
      have hzw_ball : sw • w ∈ Metric.ball (0 : E3) 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hwB ⊢
        rw [norm_smul, Real.norm_of_nonneg hsw_pos.le]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) hsw_lt1.le) hwB
      have hzw_far : @inner ℝ E3 _ (sw • w) B.mFar = B.aFar := by
        dsimp [sw]; rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hwB_pos.ne']
      have hzw_near : @inner ℝ E3 _ (sw • w) B.mNear < B.aNear :=
        (hyperplane_sign_of_one_le_wedgeEdgeDist B.hpair.symm heB_symm hzw_ball hzw_far).1 B.hbFar
      have hopen_w : IsOpen ((fun t : ℝ => t • w) ⁻¹'
          (openHalfSpace B.mNear B.aNear ∩ Metric.ball (0 : E3) 1)) :=
        ((isOpen_openHalfSpace _ _).inter Metric.isOpen_ball).preimage
          (continuous_id.smul continuous_const)
      obtain ⟨δ, hδ_pos, hw_ball⟩ := Metric.isOpen_iff.mp hopen_w sw ⟨hzw_near, hzw_ball⟩
      let sw' := max (sw / 2) (sw - δ / 2)
      have hsw'_pos : 0 < sw' := lt_of_lt_of_le (half_pos hsw_pos) (le_max_left _ _)
      have hsw'_lt : sw' < sw := max_lt (half_lt_self hsw_pos) (by linarith)
      have hsw'_lt1 : sw' < 1 := lt_trans hsw'_lt hsw_lt1
      have hsw'_in : sw' • w ∈ openHalfSpace B.mNear B.aNear ∩ Metric.ball (0 : E3) 1 := by
        apply hw_ball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by dsimp [sw']; linarith [le_max_right (sw / 2) (sw - δ / 2)], by linarith⟩
      have hsw'_WB : sw' • w ∈ B.wedgeSet ∩ Metric.ball (0 : E3) 1 := by
        refine ⟨⟨hsw'_in.1, ?_⟩, hsw'_in.2⟩
        change @inner ℝ E3 _ (sw' • w) B.mFar < B.aFar
        rw [inner_smul_left, conj_trivial]
        exact (lt_div_iff₀ hwB_pos).mp hsw'_lt
      have hsw'_FA := (hWB_sub_FA hsw'_WB).1
      change A.aFar < @inner ℝ E3 _ (sw' • w) A.mFar at hsw'_FA
      rw [inner_smul_left, conj_trivial] at hsw'_FA
      have hwA_pos : 0 < @inner ℝ E3 _ w A.mFar :=
        pos_of_mul_pos_right (lt_trans A.haFar_pos hsw'_FA) hsw'_pos.le
      change A.aFar < @inner ℝ E3 _ w A.mFar
      nlinarith
    · -- And A.farCapSet ∩ B₁ is NOT contained in B.farCapSet ∩ B₁ since t' • y ∈ FA \ FB
      intro hsub_rev
      have h1 : B.aFar < @inner ℝ E3 _ (t' • y) B.mFar := (hsub_rev ht'_FA).1
      have h2 : @inner ℝ E3 _ (t' • y) B.mFar < B.aFar := ht'_WB.1.2
      linarith
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact Or.inl (haux M₁ M₂ hdisj hyF₁ hyF₂ hlt)
  · -- t₁ = t₂ is impossible because (t₁ - ε) • y would lie in BOTH W₁ ∩ B₁ and W₂ ∩ B₁!
    exfalso
    let z := t₁ • y
    have hz_ball : z ∈ Metric.ball (0 : E3) 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hyB ⊢
      rw [norm_smul, Real.norm_of_nonneg ht₁_pos.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) ht₁_lt1.le) hyB
    have hz1 : @inner ℝ E3 _ z M₁.mFar = M₁.aFar := by
      dsimp [z, t₁]; rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hy₁_pos.ne']
    have hz2 : @inner ℝ E3 _ z M₂.mFar = M₂.aFar := by
      dsimp [z]; rw [heq]; dsimp [t₂]
      rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hy₂_pos.ne']
    have he1_symm : 1 ≤ wedgeEdgeDist M₁.aFar M₁.aNear := by
      rw [wedgeEdgeDist_symm]; exact M₁.he
    have he2_symm : 1 ≤ wedgeEdgeDist M₂.aFar M₂.aNear := by
      rw [wedgeEdgeDist_symm]; exact M₂.he
    have hnear1 : @inner ℝ E3 _ z M₁.mNear < M₁.aNear :=
      (hyperplane_sign_of_one_le_wedgeEdgeDist M₁.hpair.symm he1_symm hz_ball hz1).1 M₁.hbFar
    have hnear2 : @inner ℝ E3 _ z M₂.mNear < M₂.aNear :=
      (hyperplane_sign_of_one_le_wedgeEdgeDist M₂.hpair.symm he2_symm hz_ball hz2).1 M₂.hbFar
    have hopen_both : IsOpen ((fun t : ℝ => t • y) ⁻¹'
        (openHalfSpace M₁.mNear M₁.aNear ∩ openHalfSpace M₂.mNear M₂.aNear ∩
          Metric.ball (0 : E3) 1)) :=
      (((isOpen_openHalfSpace _ _).inter (isOpen_openHalfSpace _ _)).inter
        Metric.isOpen_ball).preimage (continuous_id.smul continuous_const)
    obtain ⟨ε, hε_pos, ht_ball⟩ :=
      Metric.isOpen_iff.mp hopen_both t₁ ⟨⟨hnear1, hnear2⟩, hz_ball⟩
    let t' := max (t₁ / 2) (t₁ - ε / 2)
    have ht'_lt1 : t' < t₁ := max_lt (half_lt_self ht₁_pos) (by linarith)
    have ht'_lt2 : t' < t₂ := heq ▸ ht'_lt1
    have ht'_in : t' • y ∈ openHalfSpace M₁.mNear M₁.aNear ∩ openHalfSpace M₂.mNear M₂.aNear ∩
        Metric.ball (0 : E3) 1 := by
      apply ht_ball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp [t']; linarith [le_max_right (t₁ / 2) (t₁ - ε / 2)], by linarith⟩
    have hW1 : t' • y ∈ M₁.wedgeSet ∩ Metric.ball (0 : E3) 1 :=
      ⟨⟨ht'_in.1.1, by change @inner ℝ E3 _ (t' • y) M₁.mFar < M₁.aFar
                       rw [inner_smul_left, conj_trivial]
                       exact (lt_div_iff₀ hy₁_pos).mp ht'_lt1⟩, ht'_in.2⟩
    have hW2 : t' • y ∈ M₂.wedgeSet ∩ Metric.ball (0 : E3) 1 :=
      ⟨⟨ht'_in.1.2, by change @inner ℝ E3 _ (t' • y) M₂.mFar < M₂.aFar
                       rw [inner_smul_left, conj_trivial]
                       exact (lt_div_iff₀ hy₂_pos).mp ht'_lt2⟩, ht'_in.2⟩
    exact Set.disjoint_left.mp hdisj hW1 hW2
  · exact Or.inr (haux M₂ M₁ hdisj.symm hyF₂ hyF₁ hgt)

private lemma convex_closedHalfSpace (n : E3) (a : ℝ) :
    Convex ℝ {w : E3 | @inner ℝ E3 _ w n ≤ a} := by
  intro w₁ hw₁ w₂ hw₂ u₁ v₁ hu₁ hv₁ huv₁
  change @inner ℝ E3 _ w₁ n ≤ a at hw₁
  change @inner ℝ E3 _ w₂ n ≤ a at hw₂
  change @inner ℝ E3 _ (u₁ • w₁ + v₁ • w₂) n ≤ a
  rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
  calc u₁ * @inner ℝ E3 _ w₁ n + v₁ * @inner ℝ E3 _ w₂ n
      ≤ u₁ * a + v₁ * a := add_le_add (mul_le_mul_of_nonneg_left hw₁ hu₁)
        (mul_le_mul_of_nonneg_left hw₂ hv₁)
    _ = (u₁ + v₁) * a := by ring
    _ = a := by rw [huv₁, one_mul]

/-- Classification of any `LocalSlot` excluding the origin whose `edgeDist` is at least `1`:
on `Metric.ball 0 1` it either coincides set-theoretically with a cap-or-empty slot, or is
the wedge of a `MiddleWedgeData`. -/
lemma classify_slot_of_one_le_edgeDist (S : LocalSlot)
    (he : 1 ≤ S.edgeDist) (h0 : (0 : E3) ∉ S.toSet) :
    (∃ S' : LocalSlot, S'.IsCapOrEmpty ∧
      S'.toSet ∩ Metric.ball (0 : E3) 1 = S.toSet ∩ Metric.ball (0 : E3) 1) ∨
    (∃ M : MiddleWedgeData, M.wedgeSet = S.toSet) := by
  cases S with
  | empty =>
      exact Or.inl ⟨.empty, trivial, rfl⟩
  | cap m hm a =>
      exact Or.inl ⟨.cap m hm a, trivial, rfl⟩
  | wedge n₁ n₂ hpair a₁ a₂ =>
      dsimp [LocalSlot.edgeDist] at he
      have ha_or : a₁ ≤ 0 ∨ a₂ ≤ 0 := by
        by_contra hboth
        push Not at hboth
        exact h0 (by simp [LocalSlot.toSet, openWedge, hboth.1, hboth.2])
      -- Handle |a₁| ≥ 1 or |a₂| ≥ 1 first
      by_cases ha1_le : a₁ ≤ -1
      · refine Or.inl ⟨.empty, trivial, ?_⟩
        ext x
        simp only [LocalSlot.toSet, empty_inter, mem_empty_iff_false, mem_inter_iff,
          false_iff, not_and]
        intro hxW hxB
        rw [Metric.mem_ball, dist_zero_right] at hxB
        have hcs := neg_le_of_abs_le (by simpa [hpair.1] using abs_real_inner_le_norm x n₁)
        have hx1 : @inner ℝ E3 _ x n₁ < a₁ := hxW.1
        linarith
      · by_cases ha2_le : a₂ ≤ -1
        · refine Or.inl ⟨.empty, trivial, ?_⟩
          ext x
          simp only [LocalSlot.toSet, empty_inter, mem_empty_iff_false, mem_inter_iff,
            false_iff, not_and]
          intro hxW hxB
          rw [Metric.mem_ball, dist_zero_right] at hxB
          have hcs := neg_le_of_abs_le (by simpa [hpair.2.1] using abs_real_inner_le_norm x n₂)
          have hx2 : @inner ℝ E3 _ x n₂ < a₂ := hxW.2
          linarith
        · by_cases ha1_ge : 1 ≤ a₁
          · refine Or.inl ⟨.cap n₂ hpair.2.1 a₂, trivial, ?_⟩
            ext x
            simp only [LocalSlot.toSet, mem_inter_iff, and_congr_left_iff]
            intro hxB
            rw [Metric.mem_ball, dist_zero_right] at hxB
            have hcs := le_of_abs_le (by simpa [hpair.1] using abs_real_inner_le_norm x n₁)
            exact ⟨fun h2 => ⟨lt_of_le_of_lt hcs (lt_of_lt_of_le hxB ha1_ge), h2⟩,
              fun h => h.2⟩
          · by_cases ha2_ge : 1 ≤ a₂
            · refine Or.inl ⟨.cap n₁ hpair.1 a₁, trivial, ?_⟩
              ext x
              simp only [LocalSlot.toSet, mem_inter_iff, and_congr_left_iff]
              intro hxB
              rw [Metric.mem_ball, dist_zero_right] at hxB
              have hcs := le_of_abs_le (by simpa [hpair.2.1] using abs_real_inner_le_norm x n₂)
              exact ⟨fun h1 => ⟨h1, lt_of_le_of_lt hcs (lt_of_lt_of_le hxB ha2_ge)⟩,
                fun h => h.1⟩
            · -- Interior offset range: -1 < a₁ < 1 and -1 < a₂ < 1
              have ha1_gt : -1 < a₁ := lt_of_not_ge ha1_le
              have ha1_lt : a₁ < 1 := lt_of_not_ge ha1_ge
              have ha2_gt : -1 < a₂ := lt_of_not_ge ha2_le
              have ha2_lt : a₂ < 1 := lt_of_not_ge ha2_ge
              let b₁ := wedgeTangentialOffset a₁ a₂
              let b₂ := wedgeTangentialOffset a₂ a₁
              have he2 : 1 ≤ wedgeEdgeDist a₂ a₁ := by rwa [wedgeEdgeDist_symm]
              have hb1_ne : b₁ ≠ 0 := by
                intro hb0
                have hsq := sq_add_wedgeTangentialOffset_sq a₁ a₂
                dsimp [b₁] at hb0; rw [hb0] at hsq
                have : 1 ≤ wedgeEdgeDist a₁ a₂ ^ 2 := by nlinarith
                have : a₁ ^ 2 < 1 := by nlinarith
                nlinarith
              have hb2_ne : b₂ ≠ 0 := by
                intro hb0
                have hsq := sq_add_wedgeTangentialOffset_sq a₂ a₁
                dsimp [b₂] at hb0; rw [hb0] at hsq
                have : 1 ≤ wedgeEdgeDist a₂ a₁ ^ 2 := by nlinarith
                have : a₂ ^ 2 < 1 := by nlinarith
                nlinarith
              have hp1_B : a₁ • n₁ ∈ Metric.ball (0 : E3) 1 := by
                rw [Metric.mem_ball, dist_zero_right, norm_smul, hpair.1, mul_one,
                  Real.norm_eq_abs, abs_lt]
                exact ⟨ha1_gt, ha1_lt⟩
              have hp1_eq : @inner ℝ E3 _ (a₁ • n₁) n₁ = a₁ := by
                rw [inner_smul_left, real_inner_self_eq_norm_sq, hpair.1,
                  conj_trivial, one_pow, mul_one]
              have hp2_B : a₂ • n₂ ∈ Metric.ball (0 : E3) 1 := by
                rw [Metric.mem_ball, dist_zero_right, norm_smul, hpair.2.1, mul_one,
                  Real.norm_eq_abs, abs_lt]
                exact ⟨ha2_gt, ha2_lt⟩
              have hp2_eq : @inner ℝ E3 _ (a₂ • n₂) n₂ = a₂ := by
                rw [inner_smul_left, real_inner_self_eq_norm_sq, hpair.2.1,
                  conj_trivial, one_pow, mul_one]
              rcases lt_or_gt_of_ne hb1_ne with hb1_neg | hb1_pos <;>
                rcases lt_or_gt_of_ne hb2_ne with hb2_neg | hb2_pos
              · -- Case b₁ < 0, b₂ < 0: W ∩ B₁ = ∅
                refine Or.inl ⟨.empty, trivial, ?_⟩
                ext x
                simp only [LocalSlot.toSet, empty_inter, mem_empty_iff_false, mem_inter_iff,
                  false_iff, not_and]
                intro hxW hxB
                have hp2_n1 : a₁ < @inner ℝ E3 _ (a₂ • n₂) n₁ :=
                  (hyperplane_sign_of_one_le_wedgeEdgeDist hpair.symm he2 hp2_B hp2_eq).2 hb2_neg
                obtain ⟨z, hzB, hz_n1, _, _, hzU⟩ :=
                  exists_segment_hyperplane_hit hxB hp2_B hxW.1 hp2_n1.le
                have hz_gt : a₂ < @inner ℝ E3 _ z n₂ :=
                  (hyperplane_sign_of_one_le_wedgeEdgeDist hpair he hzB hz_n1).2 hb1_neg
                have hx2_le : x ∈ {w : E3 | @inner ℝ E3 _ w n₂ ≤ a₂} := le_of_lt hxW.2
                have hp2_le : a₂ • n₂ ∈ {w : E3 | @inner ℝ E3 _ w n₂ ≤ a₂} := le_of_eq hp2_eq
                have hz_le : @inner ℝ E3 _ z n₂ ≤ a₂ :=
                  hzU (convex_closedHalfSpace n₂ a₂) hx2_le hp2_le
                linarith
              · -- Case b₁ < 0, b₂ > 0: W ∩ B₁ = openHalfSpace n₂ a₂ ∩ B₁
                refine Or.inl ⟨.cap n₂ hpair.2.1 a₂, trivial, ?_⟩
                ext x
                simp only [LocalSlot.toSet, mem_inter_iff, and_congr_left_iff]
                intro hxB
                refine ⟨fun hx2 => ⟨?_, hx2⟩, fun hxW => hxW.2⟩
                change @inner ℝ E3 _ x n₁ < a₁
                by_contra hge
                have hx1_ge : a₁ ≤ @inner ℝ E3 _ x n₁ := le_of_not_gt hge
                have hp2_n1 : @inner ℝ E3 _ (a₂ • n₂) n₁ < a₁ :=
                  (hyperplane_sign_of_one_le_wedgeEdgeDist hpair.symm he2 hp2_B hp2_eq).1 hb2_pos
                obtain ⟨y, hyB, hy_n1, _, _, hyU⟩ :=
                  exists_segment_hyperplane_hit hp2_B hxB hp2_n1 hx1_ge
                have hp2_le : a₂ • n₂ ∈ {w : E3 | @inner ℝ E3 _ w n₂ ≤ a₂} := le_of_eq hp2_eq
                have hx2_le : x ∈ {w : E3 | @inner ℝ E3 _ w n₂ ≤ a₂} :=
                  le_of_lt (show @inner ℝ E3 _ x n₂ < a₂ from hx2)
                have hy_le : @inner ℝ E3 _ y n₂ ≤ a₂ :=
                  hyU (convex_closedHalfSpace n₂ a₂) hp2_le hx2_le
                have hy_gt : a₂ < @inner ℝ E3 _ y n₂ :=
                  (hyperplane_sign_of_one_le_wedgeEdgeDist hpair he hyB hy_n1).2 hb1_neg
                linarith
              · -- Case b₁ > 0, b₂ < 0: W ∩ B₁ = openHalfSpace n₁ a₁ ∩ B₁
                refine Or.inl ⟨.cap n₁ hpair.1 a₁, trivial, ?_⟩
                ext x
                simp only [LocalSlot.toSet, mem_inter_iff, and_congr_left_iff]
                intro hxB
                refine ⟨fun hx1 => ⟨hx1, ?_⟩, fun hxW => hxW.1⟩
                change @inner ℝ E3 _ x n₂ < a₂
                by_contra hge
                have hx2_ge : a₂ ≤ @inner ℝ E3 _ x n₂ := le_of_not_gt hge
                have hp1_n2 : @inner ℝ E3 _ (a₁ • n₁) n₂ < a₂ :=
                  (hyperplane_sign_of_one_le_wedgeEdgeDist hpair he hp1_B hp1_eq).1 hb1_pos
                obtain ⟨y, hyB, hy_n2, _, _, hyU⟩ :=
                  exists_segment_hyperplane_hit hp1_B hxB hp1_n2 hx2_ge
                have hp1_le : a₁ • n₁ ∈ {w : E3 | @inner ℝ E3 _ w n₁ ≤ a₁} := le_of_eq hp1_eq
                have hx1_le : x ∈ {w : E3 | @inner ℝ E3 _ w n₁ ≤ a₁} :=
                  le_of_lt (show @inner ℝ E3 _ x n₁ < a₁ from hx1)
                have hy_le : @inner ℝ E3 _ y n₁ ≤ a₁ :=
                  hyU (convex_closedHalfSpace n₁ a₁) hp1_le hx1_le
                have hy_gt : a₁ < @inner ℝ E3 _ y n₁ :=
                  (hyperplane_sign_of_one_le_wedgeEdgeDist hpair.symm he2 hyB hy_n2).2 hb2_neg
                linarith
              · -- Case b₁ > 0, b₂ > 0: Middle-region wedge!
                have hsum_pos : 0 < a₁ + a₂ := by
                  have hσ := dihedralSigma_pos
                  have h1 : 0 < a₂ + (1 / 3 : ℝ) * a₁ := by
                    dsimp [b₁, wedgeTangentialOffset] at hb1_pos
                    exact (div_pos_iff_of_pos_right hσ).mp hb1_pos
                  have h2 : 0 < a₁ + (1 / 3 : ℝ) * a₂ := by
                    dsimp [b₂, wedgeTangentialOffset] at hb2_pos
                    exact (div_pos_iff_of_pos_right hσ).mp hb2_pos
                  linarith
                rcases ha_or with ha1_nonpos | ha2_nonpos
                · refine Or.inr ⟨{
                    mNear := n₁
                    mFar := n₂
                    hpair := hpair
                    aNear := a₁
                    aFar := a₂
                    haNear_gt := ha1_gt
                    haNear_le := ha1_nonpos
                    haFar_pos := by linarith
                    haFar_lt := ha2_lt
                    he := he
                    hbNear := hb1_pos
                    hbFar := hb2_pos }, rfl⟩
                · refine Or.inr ⟨{
                    mNear := n₂
                    mFar := n₁
                    hpair := hpair.symm
                    aNear := a₂
                    aFar := a₁
                    haNear_gt := ha2_gt
                    haNear_le := ha2_nonpos
                    haFar_pos := by linarith
                    haFar_lt := ha1_lt
                    he := he2
                    hbNear := hb2_pos
                    hbFar := hb1_pos }, openWedge_symm n₂ n₁ a₂ a₁⟩

/-- **Cap Replacement on `Metric.ball 0 1`**: Given any `K : LocalConfig c nw` and any subset
`Wkeep : Finset (Fin nw)` such that `1 ≤ (K.wedges j).edgeDist` for every `j ∉ Wkeep`, there
exists `K' : LocalConfig (c + (nw - Wkeep.card)) Wkeep.card` with
`K'.uncoveredFraction ≤ K.uncoveredFraction`. -/
theorem LocalConfig.exists_capReplacement_of_one_le_edgeDist {c nw : ℕ}
    (K : LocalConfig c nw) (Wkeep : Finset (Fin nw))
    (hmiss : ∀ j ∉ Wkeep, 1 ≤ (K.wedges j).edgeDist) :
    ∃ K' : LocalConfig (c + (nw - Wkeep.card)) Wkeep.card,
      K'.uncoveredFraction ≤ K.uncoveredFraction := by
  classical
  let α := Fin c ⊕ Fin nw
  let orig : α → LocalSlot
    | Sum.inl ic => K.caps ic
    | Sum.inr jw => K.wedges jw
  let Wset : Finset α := Wkeep.map ⟨Sum.inr, Sum.inr_injective⟩
  have horig_disjW : ∀ a : α,
      Disjoint ((orig a).toSet ∩ Metric.ball (0 : E3) 1)
        (openWedge K.n₀₁ K.n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1) := by
    rintro (ic | jw)
    · exact K.disj_caps_central ic
    · exact K.disj_wedges_central jw
  have horig_0 : ∀ a : α, (0 : E3) ∉ (orig a).toSet :=
    fun a => notMem_origin_of_disjoint_centralWedge K.h₀ (orig a).isOpen (horig_disjW a)
  have horig_pd : Pairwise fun a₁ a₂ : α =>
      Disjoint ((orig a₁).toSet ∩ Metric.ball (0 : E3) 1)
        ((orig a₂).toSet ∩ Metric.ball (0 : E3) 1) := by
    rintro (ic₁ | jw₁) (ic₂ | jw₂) hne
    · exact K.disj_caps fun h => hne (congrArg Sum.inl h)
    · exact K.disj_cap_wedge ic₁ jw₂
    · exact (K.disj_cap_wedge ic₂ jw₁).symm
    · exact K.disj_wedges fun h => hne (congrArg Sum.inr h)
  -- For every a ∉ Wset, 1 ≤ (orig a).edgeDist!
  have hnotW_edge : ∀ a ∉ Wset, 1 ≤ (orig a).edgeDist := by
    rintro (ic | jw) ha
    · have hcap := K.hcaps ic
      cases hS : K.caps ic with
      | empty => dsimp [orig]; rw [hS]; norm_num [LocalSlot.edgeDist]
      | cap _ _ _ => dsimp [orig]; rw [hS]; norm_num [LocalSlot.edgeDist]
      | wedge _ _ _ _ _ => rw [hS] at hcap; exact hcap.elim
    · have hjw : jw ∉ Wkeep := fun hm => ha (Finset.mem_map.mpr ⟨jw, hm, rfl⟩)
      exact hmiss jw hjw
  -- Classify every a ∉ Wset into either a cap-or-empty slot or a MiddleWedgeData
  let isMidProp : α → Prop := fun a =>
    a ∉ Wset ∧ ∃ M : MiddleWedgeData, M.wedgeSet = (orig a).toSet
  let Imid : Finset α := Finset.univ.filter isMidProp
  let midData : (a : α) → a ∈ Imid → MiddleWedgeData :=
    fun a ha => ((Finset.mem_filter.mp ha).2).2.choose
  have hmid_eq : ∀ (a : α) (ha : a ∈ Imid),
      (midData a ha).wedgeSet = (orig a).toSet :=
    fun a ha => ((Finset.mem_filter.mp ha).2).2.choose_spec
  -- Non-middle slots outside Wset have a cap-or-empty equivalent slot on B₁
  have hnonMid_cap : ∀ (a : α), a ∉ Wset → a ∉ Imid →
      ∃ S' : LocalSlot, S'.IsCapOrEmpty ∧
        S'.toSet ∩ Metric.ball (0 : E3) 1 = (orig a).toSet ∩ Metric.ball (0 : E3) 1 := by
    intro a haW haM
    rcases classify_slot_of_one_le_edgeDist (orig a) (hnotW_edge a haW) (horig_0 a) with
      hcap | hmid
    · exact hcap
    · exfalso; exact haM (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haW, hmid⟩)
  let baseSlot : α → LocalSlot := fun a =>
    if haW : a ∈ Wset then orig a
    else if haM : a ∈ Imid then .empty
    else (hnonMid_cap a haW haM).choose
  have hbase_eq : ∀ (a : α), a ∉ Imid →
      (baseSlot a).toSet ∩ Metric.ball (0 : E3) 1 = (orig a).toSet ∩ Metric.ball (0 : E3) 1 := by
    intro a haM
    dsimp [baseSlot]
    by_cases haW : a ∈ Wset
    · simp [haW]
    · simp only [haW, haM, ↓reduceDIte]
      exact (hnonMid_cap a haW haM).choose_spec.2
  have hbase_cap : ∀ a ∉ Wset, (baseSlot a).IsCapOrEmpty := by
    intro a haW
    dsimp [baseSlot]
    by_cases haM : a ∈ Imid
    · simp [haW, haM, LocalSlot.IsCapOrEmpty]
    · simp only [haW, haM, ↓reduceDIte]
      exact (hnonMid_cap a haW haM).choose_spec.1
  -- Define maximal middle-region elements Mmax ⊆ Imid
  let farSet : (a : α) → a ∈ Imid → Set E3 :=
    fun a ha => (midData a ha).farCapSet ∩ Metric.ball (0 : E3) 1
  let isMaxMid : (a : α) → a ∈ Imid → Prop := fun a ha =>
    ∀ (b : α) (hb : b ∈ Imid),
      farSet a ha ⊆ farSet b hb → farSet b hb ⊆ farSet a ha
  let Imax : Finset α := Imid.attach.filter (fun x => isMaxMid x.1 x.2) |>.map
    ⟨Subtype.val, Subtype.val_injective⟩
  have hImax_sub : Imax ⊆ Imid := by
    intro a ha
    rcases Finset.mem_map.mp ha with ⟨x, _, rfl⟩
    exact x.2
  have hImax_prop : ∀ (a : α) (ha : a ∈ Imax), isMaxMid a (hImax_sub ha) := by
    intro a ha
    rcases Finset.mem_map.mp ha with ⟨⟨x, hx⟩, hxf, rfl⟩
    exact (Finset.mem_filter.mp hxf).2
  -- Every m ∈ Imid is dominated by some m* ∈ Imax (by maximizing below-cardinality)
  have hexists_max_above : ∀ (a : α) (ha : a ∈ Imid),
      ∃ (b : α) (hb : b ∈ Imax), farSet a ha ⊆ farSet b (hImax_sub hb) := by
    intro a ha
    let belowCard : {x : α // x ∈ Imid} → ℕ := fun x =>
      (Imid.attach.filter fun y => farSet y.1 y.2 ⊆ farSet x.1 x.2).card
    let supSet : Finset {x : α // x ∈ Imid} :=
      Imid.attach.filter fun x => farSet a ha ⊆ farSet x.1 x.2
    have hmem_self : (⟨a, ha⟩ : {x : α // x ∈ Imid}) ∈ supSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Subset.rfl⟩
    obtain ⟨bSub, hb_sup, hb_max⟩ := supSet.exists_max_image belowCard ⟨⟨a, ha⟩, hmem_self⟩
    have hb_isMax : isMaxMid bSub.1 bSub.2 := by
      intro c hc hbc
      by_contra hnot_cb
      have hc_sup : (⟨c, hc⟩ : {x : α // x ∈ Imid}) ∈ supSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
          Subset.trans (Finset.mem_filter.mp hb_sup).2 hbc⟩
      have hle_card : belowCard ⟨c, hc⟩ ≤ belowCard bSub := hb_max ⟨c, hc⟩ hc_sup
      have hssub : (Imid.attach.filter fun y => farSet y.1 y.2 ⊆ farSet bSub.1 bSub.2) ⊂
          (Imid.attach.filter fun y => farSet y.1 y.2 ⊆ farSet c hc) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => Finset.mem_filter.mpr
            ⟨Finset.mem_attach _ _, Subset.trans (Finset.mem_filter.mp hy).2 hbc⟩,
          fun heq => ?_⟩
        have hc_in_c : (⟨c, hc⟩ : {x // x ∈ Imid}) ∈
            Imid.attach.filter fun y => farSet y.1 y.2 ⊆ farSet c hc :=
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Subset.rfl⟩
        rw [← heq] at hc_in_c
        exact hnot_cb (Finset.mem_filter.mp hc_in_c).2
      exact absurd (Finset.card_lt_card hssub) (not_lt_of_ge hle_card)
    have hb_Imax : bSub.1 ∈ Imax :=
      Finset.mem_map.mpr ⟨bSub, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb_isMax⟩, rfl⟩
    exact ⟨bSub.1, hb_Imax, (Finset.mem_filter.mp hb_sup).2⟩
  -- Distinct maximal middle regions have disjoint far caps!
  have hImax_far_disj : ∀ (a : α) (ha : a ∈ Imax) (b : α) (hb : b ∈ Imax),
      a ≠ b → Disjoint (farSet a (hImax_sub ha)) (farSet b (hImax_sub hb)) := by
    intro a ha b hb hne
    by_contra hnot
    rw [Set.not_disjoint_iff_nonempty_inter] at hnot
    have hdisj_ab : Disjoint ((midData a (hImax_sub ha)).wedgeSet ∩ Metric.ball (0 : E3) 1)
        ((midData b (hImax_sub hb)).wedgeSet ∩ Metric.ball (0 : E3) 1) := by
      rw [hmid_eq a (hImax_sub ha), hmid_eq b (hImax_sub hb)]
      exact horig_pd hne
    rcases MiddleWedgeData.farCap_strict_nesting
        (midData a (hImax_sub ha)) (midData b (hImax_sub hb)) hdisj_ab hnot with
      ⟨hba, hnab⟩ | ⟨hab, hnba⟩
    · exact hnab (hImax_prop b hb a (hImax_sub ha) hba)
    · exact hnba (hImax_prop a ha b (hImax_sub hb) hab)
  -- Define final replaced slots:
  -- - if a ∈ Imax: (midData a).nearCapSlot
  -- - if a ∈ Imid \ Imax: .empty
  -- - if a ∉ Imid: if baseSlot a meets some farSet m (m ∈ Imax), .empty; else baseSlot a
  let newSlot : α → LocalSlot := fun a =>
    if haMax : a ∈ Imax then (midData a (hImax_sub haMax)).nearCapSlot
    else if _ : a ∈ Imid then .empty
    else if ∃ (m : α) (hm : m ∈ Imax),
      (((baseSlot a).toSet ∩ Metric.ball (0 : E3) 1) ∩ farSet m (hImax_sub hm)).Nonempty
    then .empty
    else baseSlot a
  have hnew_cap : ∀ a ∉ Wset, (newSlot a).IsCapOrEmpty := by
    intro a haW
    dsimp [newSlot]
    split_ifs with h1 h2 h3
    · trivial
    · trivial
    · trivial
    · exact hbase_cap a haW
  have hnew_disjW : ∀ a : α,
      Disjoint ((newSlot a).toSet ∩ Metric.ball (0 : E3) 1)
        (openWedge K.n₀₁ K.n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1) := by
    intro a
    dsimp [newSlot]
    split_ifs with h1 h2 h3
    · apply MiddleWedgeData.nearCap_disj_centralWedge
      rw [hmid_eq a (hImax_sub h1)]
      exact horig_disjW a
    · simp [LocalSlot.toSet]
    · simp [LocalSlot.toSet]
    · rw [hbase_eq a h2]; exact horig_disjW a
  have hnew_pd : Pairwise fun a₁ a₂ : α =>
      Disjoint ((newSlot a₁).toSet ∩ Metric.ball (0 : E3) 1)
        ((newSlot a₂).toSet ∩ Metric.ball (0 : E3) 1) := by
    intro a₁ a₂ hne
    -- Helper: disjointness between a surviving non-Imid slot `u` and a maximal `m ∈ Imax`
    have hsurv_disj_max : ∀ (u : α) (huM : u ∉ Imid)
        (hno : ¬ ∃ (m : α) (hm : m ∈ Imax),
          (((baseSlot u).toSet ∩ Metric.ball (0 : E3) 1) ∩ farSet m (hImax_sub hm)).Nonempty)
        (m : α) (hm : m ∈ Imax),
        Disjoint ((baseSlot u).toSet ∩ Metric.ball (0 : E3) 1)
          ((midData m (hImax_sub hm)).nearCapSlot.toSet ∩ Metric.ball (0 : E3) 1) := by
      intro u huM hno m hm
      have hdisj_far : Disjoint ((baseSlot u).toSet ∩ Metric.ball (0 : E3) 1)
          (farSet m (hImax_sub hm)) := by
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne_emp
        exact hno ⟨m, hm, Set.nonempty_iff_ne_empty.mpr hne_emp⟩
      have hum_ne : u ≠ m := fun h => huM (h ▸ hImax_sub hm)
      have hdisj_wedge : Disjoint ((baseSlot u).toSet ∩ Metric.ball (0 : E3) 1)
          ((midData m (hImax_sub hm)).wedgeSet ∩ Metric.ball (0 : E3) 1) := by
        rw [hbase_eq u huM, hmid_eq m (hImax_sub hm)]
        exact horig_pd hum_ne
      exact ((midData m (hImax_sub hm)).open_convex_dichotomy
        (baseSlot u).isOpen (baseSlot u).convex hdisj_wedge).1 hdisj_far
    -- Helper: disjointness between two distinct maximal `m₁, m₂ ∈ Imax`
    have hmax_disj_max : ∀ (m₁ : α) (hm₁ : m₁ ∈ Imax) (m₂ : α) (hm₂ : m₂ ∈ Imax),
        m₁ ≠ m₂ →
        Disjoint ((midData m₁ (hImax_sub hm₁)).nearCapSlot.toSet ∩ Metric.ball (0 : E3) 1)
          ((midData m₂ (hImax_sub hm₂)).nearCapSlot.toSet ∩ Metric.ball (0 : E3) 1) := by
      intro m₁ hm₁ m₂ hm₂ hne_m
      have hW_disj : Disjoint
          ((midData m₁ (hImax_sub hm₁)).wedgeSet ∩ Metric.ball (0 : E3) 1)
          ((midData m₂ (hImax_sub hm₂)).wedgeSet ∩ Metric.ball (0 : E3) 1) := by
        rw [hmid_eq m₁ (hImax_sub hm₁), hmid_eq m₂ (hImax_sub hm₂)]
        exact horig_pd hne_m
      have hF_disj := hImax_far_disj m₁ hm₁ m₂ hm₂ hne_m
      -- First show W₁ ∩ B₁ is disjoint from nearCap₂ ∩ B₁:
      -- Could W₁ ∩ B₁ meet F₂ ∩ B₁? If so, W₁ ∩ B₁ ⊆ F₂ ∩ B₁, and then ray argument gives F₁ ∩ B₁ ⊆ F₂ ∩ B₁, contradicting hF_disj and farCapSet_nonempty!
      have hW1_disj_F2 : Disjoint
          ((midData m₁ (hImax_sub hm₁)).wedgeSet ∩ Metric.ball (0 : E3) 1)
          (farSet m₂ (hImax_sub hm₂)) := by
        by_contra hnot
        rw [Set.not_disjoint_iff_nonempty_inter] at hnot
        have hW1_sub_F2 : (midData m₁ (hImax_sub hm₁)).wedgeSet ∩ Metric.ball (0 : E3) 1 ⊆
            farSet m₂ (hImax_sub hm₂) :=
          ((midData m₂ (hImax_sub hm₂)).open_convex_dichotomy
            (isOpen_openWedge _ _ _ _) (convex_openWedge _ _ _ _) hW_disj).2 hnot
        -- Pick w ∈ F₁ ∩ B₁; walking inward slightly enters W₁ ∩ B₁ ⊆ F₂ ∩ B₁, forcing w ∈ F₂ ∩ B₁!
        obtain ⟨w, hwF1, hwB⟩ := (midData m₁ (hImax_sub hm₁)).farCapSet_nonempty
        let M1 := midData m₁ (hImax_sub hm₁)
        let M2 := midData m₂ (hImax_sub hm₂)
        change M1.aFar < @inner ℝ E3 _ w M1.mFar at hwF1
        have hw1_pos : 0 < @inner ℝ E3 _ w M1.mFar := lt_trans M1.haFar_pos hwF1
        let sw := M1.aFar / @inner ℝ E3 _ w M1.mFar
        have hsw_pos : 0 < sw := div_pos M1.haFar_pos hw1_pos
        have hsw_lt1 : sw < 1 := (div_lt_one hw1_pos).mpr hwF1
        have hzw_ball : sw • w ∈ Metric.ball (0 : E3) 1 := by
          rw [Metric.mem_ball, dist_zero_right] at hwB ⊢
          rw [norm_smul, Real.norm_of_nonneg hsw_pos.le]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) hsw_lt1.le) hwB
        have hzw_far : @inner ℝ E3 _ (sw • w) M1.mFar = M1.aFar := by
          dsimp [sw]; rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hw1_pos.ne']
        have he1_symm : 1 ≤ wedgeEdgeDist M1.aFar M1.aNear := by
          rw [wedgeEdgeDist_symm]; exact M1.he
        have hzw_near : @inner ℝ E3 _ (sw • w) M1.mNear < M1.aNear :=
          (hyperplane_sign_of_one_le_wedgeEdgeDist M1.hpair.symm he1_symm hzw_ball hzw_far).1
            M1.hbFar
        have hopen_w : IsOpen ((fun t : ℝ => t • w) ⁻¹'
            (openHalfSpace M1.mNear M1.aNear ∩ Metric.ball (0 : E3) 1)) :=
          ((isOpen_openHalfSpace _ _).inter Metric.isOpen_ball).preimage
            (continuous_id.smul continuous_const)
        obtain ⟨δ, hδ_pos, hw_ball⟩ := Metric.isOpen_iff.mp hopen_w sw ⟨hzw_near, hzw_ball⟩
        let sw' := max (sw / 2) (sw - δ / 2)
        have hsw'_pos : 0 < sw' := lt_of_lt_of_le (half_pos hsw_pos) (le_max_left _ _)
        have hsw'_lt : sw' < sw := max_lt (half_lt_self hsw_pos) (by linarith)
        have hsw'_lt1 : sw' < 1 := lt_trans hsw'_lt hsw_lt1
        have hsw'_in : sw' • w ∈ openHalfSpace M1.mNear M1.aNear ∩ Metric.ball (0 : E3) 1 := by
          apply hw_ball
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by dsimp [sw']; linarith [le_max_right (sw / 2) (sw - δ / 2)], by linarith⟩
        have hsw'_W1 : sw' • w ∈ M1.wedgeSet ∩ Metric.ball (0 : E3) 1 :=
          ⟨⟨hsw'_in.1, by change @inner ℝ E3 _ (sw' • w) M1.mFar < M1.aFar
                          rw [inner_smul_left, conj_trivial]
                          exact (lt_div_iff₀ hw1_pos).mp hsw'_lt⟩, hsw'_in.2⟩
        have hsw'_F2 := (hW1_sub_F2 hsw'_W1).1
        change M2.aFar < @inner ℝ E3 _ (sw' • w) M2.mFar at hsw'_F2
        rw [inner_smul_left, conj_trivial] at hsw'_F2
        have hw2_pos : 0 < @inner ℝ E3 _ w M2.mFar :=
          pos_of_mul_pos_right (lt_trans M2.haFar_pos hsw'_F2) hsw'_pos.le
        have hwF2 : M2.aFar < @inner ℝ E3 _ w M2.mFar := by nlinarith
        exact Set.disjoint_left.mp hF_disj ⟨hwF1, hwB⟩ ⟨hwF2, hwB⟩
      have hW1_disj_E2 : Disjoint
          ((midData m₁ (hImax_sub hm₁)).wedgeSet ∩ Metric.ball (0 : E3) 1)
          ((midData m₂ (hImax_sub hm₂)).nearCapSlot.toSet ∩ Metric.ball (0 : E3) 1) :=
        ((midData m₂ (hImax_sub hm₂)).open_convex_dichotomy
          (isOpen_openWedge _ _ _ _) (convex_openWedge _ _ _ _) hW_disj).1 hW1_disj_F2
      -- Now nearCap₂ is open, convex, and disjoint from W₁ ∩ B₁; can nearCap₂ ∩ B₁ meet F₁ ∩ B₁?
      -- If so, nearCap₂ ∩ B₁ ⊆ F₁ ∩ B₁, so F₂ ∩ B₁ ⊆ nearCap₂ ∩ B₁ ⊆ F₁ ∩ B₁, contradicting hF_disj!
      have hE2_disj_F1 : Disjoint
          ((midData m₂ (hImax_sub hm₂)).nearCapSlot.toSet ∩ Metric.ball (0 : E3) 1)
          (farSet m₁ (hImax_sub hm₁)) := by
        by_contra hnot
        rw [Set.not_disjoint_iff_nonempty_inter] at hnot
        have hE2_sub_F1 := ((midData m₁ (hImax_sub hm₁)).open_convex_dichotomy
          (midData m₂ (hImax_sub hm₂)).nearCapSlot.isOpen
          (midData m₂ (hImax_sub hm₂)).nearCapSlot.convex hW1_disj_E2.symm).2 hnot
        obtain ⟨w, hwF2⟩ := (midData m₂ (hImax_sub hm₂)).farCapSet_nonempty
        have hwF1 := hE2_sub_F1 ((midData m₂ (hImax_sub hm₂)).farCapSet_sub_nearCap hwF2)
        exact Set.disjoint_left.mp hF_disj hwF1 hwF2
      exact (((midData m₁ (hImax_sub hm₁)).open_convex_dichotomy
        (midData m₂ (hImax_sub hm₂)).nearCapSlot.isOpen
        (midData m₂ (hImax_sub hm₂)).nearCapSlot.convex hW1_disj_E2.symm).1 hE2_disj_F1).symm
    by_cases h1a : a₁ ∈ Imax
    · have ha1 : newSlot a₁ = (midData a₁ (hImax_sub h1a)).nearCapSlot := by
        dsimp [newSlot]; simp [h1a]
      rw [ha1]
      by_cases h1b : a₂ ∈ Imax
      · have ha2 : newSlot a₂ = (midData a₂ (hImax_sub h1b)).nearCapSlot := by
          dsimp [newSlot]; simp [h1b]
        rw [ha2]; exact hmax_disj_max a₁ h1a a₂ h1b hne
      · by_cases h2b : a₂ ∈ Imid
        · have ha2 : newSlot a₂ = .empty := by dsimp [newSlot]; simp [h1b, h2b]
          rw [ha2]; simp [LocalSlot.toSet]
        · by_cases h3b : ∃ (m : α) (hm : m ∈ Imax),
              (((baseSlot a₂).toSet ∩ Metric.ball (0 : E3) 1) ∩ farSet m (hImax_sub hm)).Nonempty
          · have ha2 : newSlot a₂ = .empty := by dsimp [newSlot]; simp [h1b, h2b, h3b]
            rw [ha2]; simp [LocalSlot.toSet]
          · have ha2 : newSlot a₂ = baseSlot a₂ := by dsimp [newSlot]; simp [h1b, h2b, h3b]
            rw [ha2]; exact (hsurv_disj_max a₂ h2b h3b a₁ h1a).symm
    · by_cases h2a : a₁ ∈ Imid
      · have ha1 : newSlot a₁ = .empty := by dsimp [newSlot]; simp [h1a, h2a]
        rw [ha1]; simp [LocalSlot.toSet]
      · by_cases h3a : ∃ (m : α) (hm : m ∈ Imax),
            (((baseSlot a₁).toSet ∩ Metric.ball (0 : E3) 1) ∩ farSet m (hImax_sub hm)).Nonempty
        · have ha1 : newSlot a₁ = .empty := by dsimp [newSlot]; simp [h1a, h2a, h3a]
          rw [ha1]; simp [LocalSlot.toSet]
        · have ha1 : newSlot a₁ = baseSlot a₁ := by dsimp [newSlot]; simp [h1a, h2a, h3a]
          rw [ha1]
          by_cases h1b : a₂ ∈ Imax
          · have ha2 : newSlot a₂ = (midData a₂ (hImax_sub h1b)).nearCapSlot := by
              dsimp [newSlot]; simp [h1b]
            rw [ha2]; exact hsurv_disj_max a₁ h2a h3a a₂ h1b
          · by_cases h2b : a₂ ∈ Imid
            · have ha2 : newSlot a₂ = .empty := by dsimp [newSlot]; simp [h1b, h2b]
              rw [ha2]; simp [LocalSlot.toSet]
            · by_cases h3b : ∃ (m : α) (hm : m ∈ Imax),
                  (((baseSlot a₂).toSet ∩ Metric.ball (0 : E3) 1) ∩
                    farSet m (hImax_sub hm)).Nonempty
              · have ha2 : newSlot a₂ = .empty := by dsimp [newSlot]; simp [h1b, h2b, h3b]
                rw [ha2]; simp [LocalSlot.toSet]
              · have ha2 : newSlot a₂ = baseSlot a₂ := by dsimp [newSlot]; simp [h1b, h2b, h3b]
                rw [ha2, hbase_eq a₁ h2a, hbase_eq a₂ h2b]
                exact horig_pd hne
  -- Union containment: every original slot in B₁ is contained in the union of newSlot in B₁!
  have hunion_sub : (⋃ a : α, (orig a).toSet ∩ Metric.ball (0 : E3) 1) ⊆
      (⋃ a : α, (newSlot a).toSet ∩ Metric.ball (0 : E3) 1) := by
    refine iUnion_subset fun a => ?_
    by_cases haMax : a ∈ Imax
    · refine Subset.trans ?_ (subset_iUnion (fun b => (newSlot b).toSet ∩ Metric.ball (0 : E3) 1) a)
      dsimp [newSlot]; simp only [haMax, ↓reduceDIte]
      rw [← hmid_eq a (hImax_sub haMax)]
      exact inter_subset_inter_left _ (midData a (hImax_sub haMax)).wedgeSet_sub_nearCap
    · by_cases haM : a ∈ Imid
      · obtain ⟨m, hm, hsub_far⟩ := hexists_max_above a haM
        refine Subset.trans ?_ (subset_iUnion (fun b => (newSlot b).toSet ∩ Metric.ball (0 : E3) 1) m)
        dsimp [newSlot]; simp only [hm, ↓reduceDIte]
        have hne_am : a ≠ m := fun h => haMax (h ▸ hm)
        -- Since F_a ∩ B₁ ⊆ F_m ∩ B₁ and F_a ∩ B₁ is nonempty, what about W_a ∩ B₁?
        -- If W_a ∩ B₁ is empty, trivial; if W_a ∩ B₁ is nonempty, can W_a ∩ B₁ be disjoint from F_m ∩ B₁?
        -- Wait: pick x ∈ W_a ∩ B₁; wait — why is W_a ∩ B₁ ⊆ nearCap_m ∩ B₁?
        -- Because nearCap_m is open & convex! Wait: earlier in farCap_strict_nesting (when t_m < t_a for y ∈ F_a ∩ F_m ∩ B₁), we showed W_a ∩ B₁ meets F_m ∩ B₁, so W_a ∩ B₁ ⊆ F_m ∩ B₁ ⊆ nearCap_m ∩ B₁!
        obtain ⟨y, hyFa⟩ := (midData a haM).farCapSet_nonempty
        have hyFm := hsub_far hyFa
        have hdisj_am : Disjoint ((midData a haM).wedgeSet ∩ Metric.ball (0 : E3) 1)
            ((midData m (hImax_sub hm)).wedgeSet ∩ Metric.ball (0 : E3) 1) := by
          rw [hmid_eq a haM, hmid_eq m (hImax_sub hm)]
          exact horig_pd hne_am
        -- Check whether W_a ∩ B₁ meets F_m ∩ B₁: walk along y!
        let Ma := midData a haM
        let Mm := midData m (hImax_sub hm)
        have hya : Ma.aFar < @inner ℝ E3 _ y Ma.mFar := hyFa.1
        have hym : Mm.aFar < @inner ℝ E3 _ y Mm.mFar := hyFm.1
        have hyB : y ∈ Metric.ball (0 : E3) 1 := hyFa.2
        have hya_pos : 0 < @inner ℝ E3 _ y Ma.mFar := lt_trans Ma.haFar_pos hya
        have hym_pos : 0 < @inner ℝ E3 _ y Mm.mFar := lt_trans Mm.haFar_pos hym
        -- By farCap_strict_nesting, since ¬ (F_m ⊆ F_a) (otherwise a would equal F_m and be maximal!), wait: could F_m ⊆ F_a?
        -- Even simpler: by farCap_strict_nesting on ⟨y, hyFa, hyFm⟩, either (F_m ⊆ F_a ∧ ¬ F_a ⊆ F_m) [contradicting hsub_far : F_a ⊆ F_m!] or (F_a ⊆ F_m ∧ ¬ F_m ⊆ F_a)!
        -- And why did t_m < t_a hold? Because if t_a ≤ t_m, either t_a < t_m (giving F_m ⊂ F_a, contradicting F_a ⊆ F_m) or t_a = t_m (impossible!). Thus t_m < t_a, which produces t' • y ∈ (W_a ∩ B₁) ∩ (F_m ∩ B₁), giving W_a ∩ B₁ ⊆ F_m ∩ B₁ ⊆ nearCap_m ∩ B₁!
        have hWa_meet_Fm : ((Ma.wedgeSet ∩ Metric.ball (0 : E3) 1) ∩
            (Mm.farCapSet ∩ Metric.ball (0 : E3) 1)).Nonempty := by
          let ta := Ma.aFar / @inner ℝ E3 _ y Ma.mFar
          let tm := Mm.aFar / @inner ℝ E3 _ y Mm.mFar
          have htm_lt_ta : tm < ta := by
            by_contra hge
            have hta_le_tm : ta ≤ tm := le_of_not_gt hge
            have hta_pos : 0 < ta := div_pos Ma.haFar_pos hya_pos
            have hta_lt1 : ta < 1 := (div_lt_one hya_pos).mpr hya
            have hza_B : (ta • y) ∈ Metric.ball (0 : E3) 1 := by
              rw [Metric.mem_ball, dist_zero_right] at hyB ⊢
              rw [norm_smul, Real.norm_of_nonneg hta_pos.le]
              exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) hta_lt1.le) hyB
            have hza_far : @inner ℝ E3 _ (ta • y) Ma.mFar = Ma.aFar := by
              dsimp [ta]; rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hya_pos.ne']
            have hea_symm : 1 ≤ wedgeEdgeDist Ma.aFar Ma.aNear := by
              rw [wedgeEdgeDist_symm]; exact Ma.he
            have hza_near : @inner ℝ E3 _ (ta • y) Ma.mNear < Ma.aNear :=
              (hyperplane_sign_of_one_le_wedgeEdgeDist Ma.hpair.symm hea_symm hza_B hza_far).1
                Ma.hbFar
            rcases eq_or_lt_of_le hta_le_tm with heq_t | hlt_t
            · have hzm_far : @inner ℝ E3 _ (ta • y) Mm.mFar = Mm.aFar := by
                rw [heq_t]; dsimp [tm]
                rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hym_pos.ne']
              have hem_symm : 1 ≤ wedgeEdgeDist Mm.aFar Mm.aNear := by
                rw [wedgeEdgeDist_symm]; exact Mm.he
              have hzm_near : @inner ℝ E3 _ (ta • y) Mm.mNear < Mm.aNear :=
                (hyperplane_sign_of_one_le_wedgeEdgeDist Mm.hpair.symm hem_symm hza_B hzm_far).1
                  Mm.hbFar
              have hop : IsOpen ((fun t : ℝ => t • y) ⁻¹'
                  (openHalfSpace Ma.mNear Ma.aNear ∩ openHalfSpace Mm.mNear Mm.aNear ∩
                    Metric.ball (0 : E3) 1)) :=
                (((isOpen_openHalfSpace _ _).inter (isOpen_openHalfSpace _ _)).inter
                  Metric.isOpen_ball).preimage (continuous_id.smul continuous_const)
              obtain ⟨ε, hε_pos, htb⟩ :=
                Metric.isOpen_iff.mp hop ta ⟨⟨hza_near, hzm_near⟩, hza_B⟩
              let t' := max (ta / 2) (ta - ε / 2)
              have ht'_lt : t' < ta := max_lt (half_lt_self hta_pos) (by linarith)
              have ht'_in : t' • y ∈ openHalfSpace Ma.mNear Ma.aNear ∩
                  openHalfSpace Mm.mNear Mm.aNear ∩ Metric.ball (0 : E3) 1 := by
                apply htb; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by dsimp [t']; linarith [le_max_right (ta / 2) (ta - ε / 2)], by linarith⟩
              exact Set.disjoint_left.mp hdisj_am
                ⟨⟨ht'_in.1.1, by change @inner ℝ E3 _ (t' • y) Ma.mFar < Ma.aFar
                                 rw [inner_smul_left, conj_trivial]
                                 exact (lt_div_iff₀ hya_pos).mp ht'_lt⟩, ht'_in.2⟩
                ⟨⟨ht'_in.1.2, by change @inner ℝ E3 _ (t' • y) Mm.mFar < Mm.aFar
                                 rw [inner_smul_left, conj_trivial]
                                 have ht'_lt_tm : t' < tm := by linarith
                                 exact (lt_div_iff₀ hym_pos).mp ht'_lt_tm⟩, ht'_in.2⟩
            · -- ta < tm: pick t' ∈ (ta, tm) near tm; then t' • y ∈ Fa ∩ Wm, contradicting Fa ⊆ Fm!
              have htm_pos : 0 < tm := div_pos Mm.haFar_pos hym_pos
              have htm_lt1 : tm < 1 := (div_lt_one hym_pos).mpr hym
              have hzm_B : (tm • y) ∈ Metric.ball (0 : E3) 1 := by
                rw [Metric.mem_ball, dist_zero_right] at hyB ⊢
                rw [norm_smul, Real.norm_of_nonneg htm_pos.le]
                exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) htm_lt1.le) hyB
              have hzm_far : @inner ℝ E3 _ (tm • y) Mm.mFar = Mm.aFar := by
                dsimp [tm]; rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hym_pos.ne']
              have hem_symm : 1 ≤ wedgeEdgeDist Mm.aFar Mm.aNear := by
                rw [wedgeEdgeDist_symm]; exact Mm.he
              have hzm_near : @inner ℝ E3 _ (tm • y) Mm.mNear < Mm.aNear :=
                (hyperplane_sign_of_one_le_wedgeEdgeDist Mm.hpair.symm hem_symm hzm_B hzm_far).1
                  Mm.hbFar
              have hop : IsOpen ((fun t : ℝ => t • y) ⁻¹'
                  (openHalfSpace Mm.mNear Mm.aNear ∩ Metric.ball (0 : E3) 1)) :=
                ((isOpen_openHalfSpace _ _).inter Metric.isOpen_ball).preimage
                  (continuous_id.smul continuous_const)
              obtain ⟨ε, hε_pos, htb⟩ := Metric.isOpen_iff.mp hop tm ⟨hzm_near, hzm_B⟩
              let t' := max ((ta + tm) / 2) (tm - ε / 2)
              have ht'_gt : ta < t' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
              have ht'_lt : t' < tm := max_lt (by linarith) (by linarith)
              have ht'_in : t' • y ∈ openHalfSpace Mm.mNear Mm.aNear ∩ Metric.ball (0 : E3) 1 := by
                apply htb; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by dsimp [t']; linarith [le_max_right ((ta + tm) / 2) (tm - ε / 2)],
                       by linarith⟩
              have ht'_Fa : t' • y ∈ farSet a haM :=
                ⟨by change Ma.aFar < @inner ℝ E3 _ (t' • y) Ma.mFar
                    rw [inner_smul_left, conj_trivial]
                    exact (div_lt_iff₀ hya_pos).mp ht'_gt, ht'_in.2⟩
              have ht'_Fm : Mm.aFar < @inner ℝ E3 _ (t' • y) Mm.mFar := (hsub_far ht'_Fa).1
              have ht'_lt_m : @inner ℝ E3 _ (t' • y) Mm.mFar < Mm.aFar := by
                rw [inner_smul_left, conj_trivial]
                exact (lt_div_iff₀ hym_pos).mp ht'_lt
              linarith
          have hta_pos : 0 < ta := div_pos Ma.haFar_pos hya_pos
          have hta_lt1 : ta < 1 := (div_lt_one hya_pos).mpr hya
          have hza_B : (ta • y) ∈ Metric.ball (0 : E3) 1 := by
            rw [Metric.mem_ball, dist_zero_right] at hyB ⊢
            rw [norm_smul, Real.norm_of_nonneg hta_pos.le]
            exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) hta_lt1.le) hyB
          have hza_far : @inner ℝ E3 _ (ta • y) Ma.mFar = Ma.aFar := by
            dsimp [ta]; rw [inner_smul_left, conj_trivial, div_mul_cancel₀ _ hya_pos.ne']
          have hea_symm : 1 ≤ wedgeEdgeDist Ma.aFar Ma.aNear := by
            rw [wedgeEdgeDist_symm]; exact Ma.he
          have hza_near : @inner ℝ E3 _ (ta • y) Ma.mNear < Ma.aNear :=
            (hyperplane_sign_of_one_le_wedgeEdgeDist Ma.hpair.symm hea_symm hza_B hza_far).1
              Ma.hbFar
          have hop : IsOpen ((fun t : ℝ => t • y) ⁻¹'
              (openHalfSpace Ma.mNear Ma.aNear ∩ Metric.ball (0 : E3) 1)) :=
            ((isOpen_openHalfSpace _ _).inter Metric.isOpen_ball).preimage
              (continuous_id.smul continuous_const)
          obtain ⟨ε, hε_pos, htb⟩ := Metric.isOpen_iff.mp hop ta ⟨hza_near, hza_B⟩
          let t' := max ((tm + ta) / 2) (ta - ε / 2)
          have ht'_gt : tm < t' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have ht'_lt : t' < ta := max_lt (by linarith) (by linarith)
          have ht'_in : t' • y ∈ openHalfSpace Ma.mNear Ma.aNear ∩ Metric.ball (0 : E3) 1 := by
            apply htb; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by dsimp [t']; linarith [le_max_right ((tm + ta) / 2) (ta - ε / 2)], by linarith⟩
          exact ⟨t' • y,
            ⟨⟨ht'_in.1, by change @inner ℝ E3 _ (t' • y) Ma.mFar < Ma.aFar
                           rw [inner_smul_left, conj_trivial]
                           exact (lt_div_iff₀ hya_pos).mp ht'_lt⟩, ht'_in.2⟩,
            ⟨by change Mm.aFar < @inner ℝ E3 _ (t' • y) Mm.mFar
                rw [inner_smul_left, conj_trivial]
                exact (div_lt_iff₀ hym_pos).mp ht'_gt, ht'_in.2⟩⟩
        rw [← hmid_eq a haM]
        exact Subset.trans
          ((Mm.open_convex_dichotomy (isOpen_openWedge _ _ _ _) (convex_openWedge _ _ _ _)
            hdisj_am).2 hWa_meet_Fm)
          Mm.farCapSet_sub_nearCap
      · -- a ∉ Imid
        by_cases hex : ∃ (m : α) (hm : m ∈ Imax),
            (((baseSlot a).toSet ∩ Metric.ball (0 : E3) 1) ∩ farSet m (hImax_sub hm)).Nonempty
        · rcases hex with ⟨m, hm, hmeet⟩
          refine Subset.trans ?_
            (subset_iUnion (fun b => (newSlot b).toSet ∩ Metric.ball (0 : E3) 1) m)
          dsimp [newSlot]; simp only [hm, ↓reduceDIte]
          rw [← hbase_eq a haM]
          have hne_am : a ≠ m := fun h => haM (h ▸ hImax_sub hm)
          have hdisj_am : Disjoint ((baseSlot a).toSet ∩ Metric.ball (0 : E3) 1)
              ((midData m (hImax_sub hm)).wedgeSet ∩ Metric.ball (0 : E3) 1) := by
            rw [hbase_eq a haM, hmid_eq m (hImax_sub hm)]
            exact horig_pd hne_am
          exact Subset.trans
            (((midData m (hImax_sub hm)).open_convex_dichotomy
              (baseSlot a).isOpen (baseSlot a).convex hdisj_am).2 hmeet)
            (midData m (hImax_sub hm)).farCapSet_sub_nearCap
        · refine Subset.trans ?_
            (subset_iUnion (fun b => (newSlot b).toSet ∩ Metric.ball (0 : E3) 1) a)
          dsimp [newSlot]; simp only [haMax, haM, hex, ↓reduceDIte, ↓reduceIte]
          rw [hbase_eq a haM]
  -- Card computations for Wset and Finset.univ \ Wset
  have hW_card : Wset.card = Wkeep.card := Finset.card_map _
  have hC_card : (Finset.univ \ Wset).card = c + (nw - Wkeep.card) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, hW_card]
    have hle : Wkeep.card ≤ nw := by
      simpa using Finset.card_le_univ Wkeep
    omega
  let K' := LocalConfig.ofFinsetPartition K.h₀ newSlot Wset hC_card hW_card
    hnew_cap hnew_disjW hnew_pd
  refine ⟨K', ?_⟩
  rw [LocalConfig.uncoveredFraction_ofFinsetPartition]
  unfold LocalConfig.uncoveredFraction
  have horig_sum : (∑ ic : Fin c, ballFraction (K.caps ic).toSet) +
      (∑ jw : Fin nw, ballFraction (K.wedges jw).toSet) =
      ∑ a : α, ballFraction (orig a).toSet := by
    rw [Fintype.sum_sum_type]
  rw [add_assoc, horig_sum]
  -- Compare ∑ a, ballFraction (orig a) ≤ ∑ a, ballFraction (newSlot a) via measure_mono hunion_sub
  have hvol_orig : (∑ a : α, volume ((orig a).toSet ∩ Metric.ball (0 : E3) 1)) =
      volume (⋃ a : α, (orig a).toSet ∩ Metric.ball (0 : E3) 1) := by
    have hu : (⋃ a : α, (orig a).toSet ∩ Metric.ball (0 : E3) 1) =
        ⋃ a ∈ (Finset.univ : Finset α), (orig a).toSet ∩ Metric.ball (0 : E3) 1 := by
      ext x; simp
    rw [hu]
    exact (measure_biUnion_finset (fun a _ b _ h => horig_pd h)
      fun a _ => ((orig a).isOpen.inter Metric.isOpen_ball).measurableSet).symm
  have hvol_new : (∑ a : α, volume ((newSlot a).toSet ∩ Metric.ball (0 : E3) 1)) =
      volume (⋃ a : α, (newSlot a).toSet ∩ Metric.ball (0 : E3) 1) := by
    have hu : (⋃ a : α, (newSlot a).toSet ∩ Metric.ball (0 : E3) 1) =
        ⋃ a ∈ (Finset.univ : Finset α), (newSlot a).toSet ∩ Metric.ball (0 : E3) 1 := by
      ext x; simp
    rw [hu]
    exact (measure_biUnion_finset (fun a _ b _ h => hnew_pd h)
      fun a _ => ((newSlot a).isOpen.inter Metric.isOpen_ball).measurableSet).symm
  have hvol_le : (∑ a : α, volume ((orig a).toSet ∩ Metric.ball (0 : E3) 1)) ≤
      (∑ a : α, volume ((newSlot a).toSet ∩ Metric.ball (0 : E3) 1)) := by
    rw [hvol_orig, hvol_new]; exact measure_mono hunion_sub
  have hfin_new : (∑ a : α, volume ((newSlot a).toSet ∩ Metric.ball (0 : E3) 1)) ≠ ⊤ := by
    rw [hvol_new]
    exact ((measure_mono (iUnion_subset fun _ => inter_subset_right)).trans_lt
      measure_ball_lt_top).ne
  have hto := ENNReal.toReal_mono hfin_new hvol_le
  rw [ENNReal.toReal_sum fun a _ =>
        ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne,
      ENNReal.toReal_sum fun a _ =>
        ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne] at hto
  have hdiv := div_le_div_of_nonneg_right hto (by positivity : (0 : ℝ) ≤ 4 * Real.pi / 3)
  rw [Finset.sum_div, Finset.sum_div] at hdiv
  change (∑ a : α, ballFraction (orig a).toSet) ≤
    ∑ a : α, ballFraction (newSlot a).toSet at hdiv
  linarith

/-! ## Edge-Distance Sorting and Restriction Reduction -/

/-- **Edge-Distance Sorted Reduction**: For any `K : LocalConfig c nw`, sorting the `nw`
noncentral wedge slots by `edgeDist` yields a permutation `τ : Equiv.Perm (Fin nw)` and sorted
edge distances `e k = (K.wedges (τ k)).edgeDist` (`0 ≤ e k`) such that for every `k : Fin nw`,
`ValidLocalBound (c + nw - k.val) (k.val + 1) ρ → min (e k) 1 ^ 3 * ρ ≤ K.uncoveredFraction`. -/
theorem LocalConfig.exists_sorted_edgeDist_bounds {c nw : ℕ} (K : LocalConfig c nw) :
    ∃ (τ : Equiv.Perm (Fin nw)),
      let e : Fin nw → ℝ := fun k => (K.wedges (τ k)).edgeDist
      (∀ k, 0 ≤ e k) ∧
      (∀ (k : Fin nw) (ρ : ℝ),
        ValidLocalBound (c + nw - k.val) (k.val + 1) ρ →
          min (e k) 1 ^ 3 * ρ ≤ K.uncoveredFraction) := by
  let rawE : Fin nw → ℝ := fun j => (K.wedges j).edgeDist
  let τ : Equiv.Perm (Fin nw) := Tuple.sort rawE
  have hmono : Monotone (rawE ∘ τ) := Tuple.monotone_sort rawE
  refine ⟨τ, fun k => (K.wedges (τ k)).edgeDist_nonneg, ?_⟩
  intro k ρ hvalid
  let ek := (K.wedges (τ k)).edgeDist
  let s := min ek 1
  have hs_nn : 0 ≤ s := le_min ((K.wedges (τ k)).edgeDist_nonneg) zero_le_one
  have hs_le1 : s ≤ 1 := min_le_right _ _
  change s ^ 3 * ρ ≤ K.uncoveredFraction
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · rw [← hs0]; norm_num; exact K.uncoveredFraction_nonneg
  · let Ks := K.rescale hs_pos hs_le1
    have htr := K.rescale_uncoveredFraction_le hs_pos hs_le1
    let Wkeep : Finset (Fin nw) :=
      (Finset.univ.filter fun i : Fin nw => i.val < k.val).map ⟨τ, τ.injective⟩
    have hWkeep_card : Wkeep.card = k.val := by
      rw [Finset.card_map]
      have heq : (Finset.univ.filter fun i : Fin nw => i.val < k.val) =
          Finset.univ.map ⟨fun i : Fin k.val => ⟨i.val, lt_trans i.isLt k.isLt⟩,
            fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩,
          by rintro ⟨⟨v, hv⟩, rfl⟩; exact hv⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    have hmiss : ∀ j ∉ Wkeep, 1 ≤ (Ks.wedges j).edgeDist := by
      intro j hj
      have hk_le : k.val ≤ (τ.symm j).val := by
        by_contra hlt
        apply hj
        exact Finset.mem_map.mpr ⟨τ.symm j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩,
          τ.apply_symm_apply j⟩
      have he_ge : ek ≤ (K.wedges j).edgeDist := by
        have hm := hmono (Fin.le_def.mpr hk_le)
        simpa [rawE, ek, τ.apply_symm_apply] using hm
      have hs_le_ej : s ≤ (K.wedges j).edgeDist := le_trans (min_le_left _ _) he_ge
      dsimp [Ks, LocalConfig.rescale]
      cases hSj : K.wedges j with
      | empty => norm_num [LocalSlot.rescale, LocalSlot.edgeDist]
      | cap _ _ _ => norm_num [LocalSlot.rescale, LocalSlot.edgeDist]
      | wedge n₁ n₂ hp a₁ a₂ =>
          rw [hSj] at hs_le_ej
          dsimp [LocalSlot.edgeDist] at hs_le_ej
          dsimp [LocalSlot.rescale, LocalSlot.edgeDist]
          rw [wedgeEdgeDist_div a₁ a₂ hs_pos]
          exact (one_le_div hs_pos).mpr hs_le_ej
    obtain ⟨K', hK'_le⟩ := Ks.exists_capReplacement_of_one_le_edgeDist Wkeep hmiss
    have hc_eq : c + (nw - k.val) = c + nw - k.val := by
      have hk_le : k.val ≤ nw := le_of_lt k.isLt
      omega
    have hK'_ge : ρ ≤ K'.uncoveredFraction := by
      revert K'
      rw [hWkeep_card, hc_eq]
      intro K' _
      exact hvalid k.val rfl K'
    exact le_trans
      (mul_le_mul_of_nonneg_left (le_trans hK'_ge hK'_le) (pow_nonneg hs_nn 3)) htr

end TruthMines.TetrahedronPackingDensity
