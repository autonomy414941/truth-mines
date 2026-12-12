import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bi-Lipschitz Corner-Transport Homeomorphisms for Semigraphical Jordan Curves

Let `a < b` and `κ > 0`. Suppose `f : ℝ → ℝ` satisfies `f a = f b = 0`, `0 ≤ f x` on `[a, b]`,
and `LipschitzOnWith L f (Set.Icc a b)` with `L < √(1 + κ²) - κ` (equivalently
`2 * κ * L + L ^ 2 < 1`; for squares `κ = 1`, `L < √2 - 1`), while `g : ℝ → ℝ` is an arbitrary
continuous function on `[a, b]` with `g a = g b = 0` and `f x < g x` on `(a, b)`.

This module constructs the global bi-Lipschitz planar corner homeomorphisms attached to the
zero-extended lower graph `fExt = zeroExtend a b f`:

* `sourceCornerHomeomorph`: maps `(t, u) ∈ ℝ × ℝ` to the upper-left corner
  `pLeft = (t - κ * (fExt u - fExt t), fExt t + κ * (u - t))` of the positively oriented
  `κ`-rectangle resting on `pBase = (t, fExt t)` and `pRight = (u, fExt u)`.
* `targetCornerHomeomorph`: maps `(t, u) ∈ ℝ × ℝ` to the upper-right corner
  `pTop = (u - κ * (fExt u - fExt t), fExt u + κ * (u - t))` of the same `κ`-rectangle.
* `cornerTransportHomeomorph`: the composition
  `sourceCornerHomeomorph.symm.trans targetCornerHomeomorph`, which fixes the lower graph
  `{(x, fExt x)}` pointwise, preserves the strict open epigraph `{(x, y) | fExt x < y}`, and
  forces every root of `gExt (𝒯(s, g s)).1 = (𝒯(s, g s)).2` on `(a, b)` to place all four
  rectangle vertices strictly inside the open graph arcs over `(a, b)`.
-/

noncomputable section

open scoped NNReal ENNReal

namespace TruthMines.InscribedSquareRoughOverLipschitz

/-! ## Euclidean Rectangles, Squares, and Two-Graph Jordan Curves -/

/-- Four planar points `(pBase, pRight, pTop, pLeft)` form a nondegenerate positively oriented
Euclidean rectangle of aspect ratio `κ = |pLeft - pBase| / |pRight - pBase| > 0` when `pBase ≠ pRight`,
`pLeft - pBase` is obtained from `pRight - pBase` by counterclockwise rotation by `π / 2` scaled by `κ`,
and `pTop - pBase = (pRight - pBase) + (pLeft - pBase)`. -/
def IsNondegeneratePositiveRectangle (κ : ℝ) (pBase pRight pTop pLeft : ℝ × ℝ) : Prop :=
  0 < κ ∧
    pBase ≠ pRight ∧
    pLeft.1 - pBase.1 = -κ * (pRight.2 - pBase.2) ∧
    pLeft.2 - pBase.2 = κ * (pRight.1 - pBase.1) ∧
    pTop.1 - pBase.1 = (pRight.1 - pBase.1) + (pLeft.1 - pBase.1) ∧
    pTop.2 - pBase.2 = (pRight.2 - pBase.2) + (pLeft.2 - pBase.2)

/-- Four planar points `(pBase, pRight, pTop, pLeft)` form a nondegenerate positively oriented
Euclidean square when they form a nondegenerate positively oriented rectangle of unit aspect ratio. -/
def IsNondegeneratePositiveSquare (pBase pRight pTop pLeft : ℝ × ℝ) : Prop :=
  IsNondegeneratePositiveRectangle 1 pBase pRight pTop pLeft

theorem IsNondegeneratePositiveRectangle.base_side_sq_pos
    {κ : ℝ} {pBase pRight pTop pLeft : ℝ × ℝ}
    (h : IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft) :
    0 < (pRight.1 - pBase.1) ^ 2 + (pRight.2 - pBase.2) ^ 2 := by
  rcases h with ⟨_, hne, _, _, _, _⟩
  by_contra hnot
  have hle : (pRight.1 - pBase.1) ^ 2 + (pRight.2 - pBase.2) ^ 2 ≤ 0 := le_of_not_gt hnot
  have hfst : pRight.1 - pBase.1 = 0 := by
    nlinarith [sq_nonneg (pRight.1 - pBase.1), sq_nonneg (pRight.2 - pBase.2)]
  have hsnd : pRight.2 - pBase.2 = 0 := by
    nlinarith [sq_nonneg (pRight.1 - pBase.1), sq_nonneg (pRight.2 - pBase.2)]
  apply hne
  ext <;> linarith

theorem IsNondegeneratePositiveRectangle.adjacent_orthogonality_at_base
    {κ : ℝ} {pBase pRight pTop pLeft : ℝ × ℝ}
    (h : IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft) :
    (pRight.1 - pBase.1) * (pLeft.1 - pBase.1) +
      (pRight.2 - pBase.2) * (pLeft.2 - pBase.2) = 0 := by
  rcases h with ⟨_, _, hL1, hL2, _, _⟩
  rw [hL1, hL2]
  ring

theorem IsNondegeneratePositiveRectangle.aspect_squared_length_eq
    {κ : ℝ} {pBase pRight pTop pLeft : ℝ × ℝ}
    (h : IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft) :
    (pLeft.1 - pBase.1) ^ 2 + (pLeft.2 - pBase.2) ^ 2 =
      κ ^ 2 * ((pRight.1 - pBase.1) ^ 2 + (pRight.2 - pBase.2) ^ 2) := by
  rcases h with ⟨_, _, hL1, hL2, _, _⟩
  rw [hL1, hL2]
  ring

theorem IsNondegeneratePositiveRectangle.signed_area_pos
    {κ : ℝ} {pBase pRight pTop pLeft : ℝ × ℝ}
    (h : IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft) :
    0 < (pRight.1 - pBase.1) * (pLeft.2 - pBase.2) -
      (pRight.2 - pBase.2) * (pLeft.1 - pBase.1) := by
  have hsq : 0 < (pRight.1 - pBase.1) ^ 2 + (pRight.2 - pBase.2) ^ 2 := h.base_side_sq_pos
  rcases h with ⟨hκ, _, hL1, hL2, _, _⟩
  have hid :
      (pRight.1 - pBase.1) * (pLeft.2 - pBase.2) -
          (pRight.2 - pBase.2) * (pLeft.1 - pBase.1) =
        κ * ((pRight.1 - pBase.1) ^ 2 + (pRight.2 - pBase.2) ^ 2) := by
    rw [hL1, hL2]
    ring
  rw [hid]
  exact mul_pos hκ hsq

theorem IsNondegeneratePositiveSquare.equal_adjacent_squared_lengths
    {pBase pRight pTop pLeft : ℝ × ℝ}
    (h : IsNondegeneratePositiveSquare pBase pRight pTop pLeft) :
    (pLeft.1 - pBase.1) ^ 2 + (pLeft.2 - pBase.2) ^ 2 =
      (pRight.1 - pBase.1) ^ 2 + (pRight.2 - pBase.2) ^ 2 := by
  simpa using h.aspect_squared_length_eq

/-- The open graph arc `{(x, h x) | x ∈ (a, b)}` in `ℝ × ℝ`. -/
def OpenGraphArc (a b : ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  (fun x => (x, h x)) '' Set.Ioo a b

/-- The closed graph arc `{(x, h x) | x ∈ [a, b]}` in `ℝ × ℝ`. -/
def ClosedGraphArc (a b : ℝ) (h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  (fun x => (x, h x)) '' Set.Icc a b

/-- The Jordan curve formed by pasting the closed graphs of `f` and `g` over `[a, b]`. -/
def TwoGraphJordanCurve (a b : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  ClosedGraphArc a b f ∪ ClosedGraphArc a b g

theorem openGraphArc_subset_closedGraphArc (a b : ℝ) (h : ℝ → ℝ) :
    OpenGraphArc a b h ⊆ ClosedGraphArc a b h :=
  Set.image_mono Set.Ioo_subset_Icc_self

/-! ## Interval Clamping and Regularity-Preserving Zero Extension -/

/-- Clamps a real coordinate `x` to the closed interval `[a, b]`. -/
def clampInterval (a b x : ℝ) : ℝ :=
  max a (min b x)

theorem clampInterval_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampInterval a b x ∈ Set.Icc a b :=
  ⟨le_max_left a (min b x), max_le hab (min_le_left b x)⟩

theorem clampInterval_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampInterval a b x = x := by
  dsimp [clampInterval]
  rw [min_eq_right hx.2, max_eq_right hx.1]

theorem clampInterval_of_le_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    clampInterval a b x = a := by
  dsimp [clampInterval]
  rw [min_eq_right (hx.trans hab), max_eq_left hx]

theorem clampInterval_of_right_le {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    clampInterval a b x = b := by
  dsimp [clampInterval]
  rw [min_eq_left hx, max_eq_right hab]

theorem abs_clampInterval_sub_le (a b x y : ℝ) :
    |clampInterval a b x - clampInterval a b y| ≤ |x - y| := by
  have hxy : -(x - y) ≤ |x - y| ∧ x - y ≤ |x - y| :=
    ⟨neg_le_abs (x - y), le_abs_self (x - y)⟩
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
    · rw [min_eq_left hbx, min_eq_left hby, sub_self, abs_zero]
      exact abs_nonneg (x - y)
    · rw [min_eq_left hbx, min_eq_right hyb, abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hxb, min_eq_left hby, abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hxb, min_eq_right hyb]
  have hm : -(min b x - min b y) ≤ |min b x - min b y| ∧
      min b x - min b y ≤ |min b x - min b y| :=
    ⟨neg_le_abs _, le_abs_self _⟩
  dsimp [clampInterval]
  rcases le_total a (min b x) with hax | hxa <;> rcases le_total a (min b y) with hay | hya
  · rw [max_eq_right hax, max_eq_right hay]
    exact hmin
  · rw [max_eq_right hax, max_eq_left hya, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left hxa, max_eq_right hay, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left hxa, max_eq_left hya, sub_self, abs_zero]
    exact abs_nonneg (x - y)

theorem edist_clampInterval_le (a b x y : ℝ) :
    edist (clampInterval a b x) (clampInterval a b y) ≤ edist x y := by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_clampInterval_sub_le a b x y)

/-- Extends `h : ℝ → ℝ` outside `[a, b]` by clamping to `[a, b]`; when `h a = h b = 0`, this is the
zero extension outside `[a, b]`. -/
def zeroExtend (a b : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  h (clampInterval a b x)

theorem zeroExtend_eq_self {a b x : ℝ} (h : ℝ → ℝ) (hx : x ∈ Set.Icc a b) :
    zeroExtend a b h x = h x := by
  dsimp [zeroExtend]
  rw [clampInterval_eq_self hx]

theorem zeroExtend_of_le_left {a b x : ℝ} {h : ℝ → ℝ} (hab : a ≤ b) (ha : h a = 0) (hx : x ≤ a) :
    zeroExtend a b h x = 0 := by
  dsimp [zeroExtend]
  rw [clampInterval_of_le_left hab hx, ha]

theorem zeroExtend_of_right_le {a b x : ℝ} {h : ℝ → ℝ} (hab : a ≤ b) (hb : h b = 0) (hx : b ≤ x) :
    zeroExtend a b h x = 0 := by
  dsimp [zeroExtend]
  rw [clampInterval_of_right_le hab hx, hb]

theorem zeroExtend_nonneg {a b : ℝ} {h : ℝ → ℝ} (hab : a ≤ b)
    (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ h x) (x : ℝ) :
    0 ≤ zeroExtend a b h x :=
  hnonneg (clampInterval a b x) (clampInterval_mem_Icc hab x)

theorem zeroExtend_le_zeroExtend {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ g x) (x : ℝ) :
    zeroExtend a b f x ≤ zeroExtend a b g x :=
  hle (clampInterval a b x) (clampInterval_mem_Icc hab x)

theorem continuous_zeroExtend {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc a b)) :
    Continuous (zeroExtend a b h) :=
  hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (clampInterval_mem_Icc hab)

theorem lipschitzWith_zeroExtend {a b : ℝ} (hab : a ≤ b) {L : ℝ≥0} {h : ℝ → ℝ}
    (hL : LipschitzOnWith L h (Set.Icc a b)) :
    LipschitzWith L (zeroExtend a b h) := by
  intro x y
  calc
    edist (zeroExtend a b h x) (zeroExtend a b h y)
        ≤ (L : ℝ≥0∞) * edist (clampInterval a b x) (clampInterval a b y) :=
      hL (clampInterval_mem_Icc hab x) (clampInterval_mem_Icc hab y)
    _ ≤ (L : ℝ≥0∞) * edist x y := by
      gcongr
      exact edist_clampInterval_le a b x y

theorem lipschitzWith_abs_sub_le {L : ℝ≥0} {fExt : ℝ → ℝ} (hf : LipschitzWith L fExt) (x y : ℝ) :
    |fExt x - fExt y| ≤ (L : ℝ) * |x - y| := by
  have hd := hf.dist_le_mul x y
  simpa only [Real.dist_eq] using hd

/-! ## Corner Maps and Threshold Equivalence -/

/-- Upper-left corner `pLeft` of the positively oriented `κ`-rectangle built on the lower-graph
chord from `pBase = (t, fExt t)` to `pRight = (u, fExt u)`. -/
def sourceCornerMap (κ : ℝ) (fExt : ℝ → ℝ) (tu : ℝ × ℝ) : ℝ × ℝ :=
  (tu.1 - κ * (fExt tu.2 - fExt tu.1), fExt tu.1 + κ * (tu.2 - tu.1))

/-- Upper-right corner `pTop` of the positively oriented `κ`-rectangle built on the lower-graph
chord from `pBase = (t, fExt t)` to `pRight = (u, fExt u)`. -/
def targetCornerMap (κ : ℝ) (fExt : ℝ → ℝ) (tu : ℝ × ℝ) : ℝ × ℝ :=
  (tu.2 - κ * (fExt tu.2 - fExt tu.1), fExt tu.2 + κ * (tu.2 - tu.1))

theorem rectangle_of_ordered_pair {κ : ℝ} (hκ : 0 < κ) (fExt : ℝ → ℝ) {t u : ℝ} (htu : t < u) :
    IsNondegeneratePositiveRectangle κ
      (t, fExt t) (u, fExt u)
      (targetCornerMap κ fExt (t, u))
      (sourceCornerMap κ fExt (t, u)) := by
  refine ⟨hκ, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hfst : t = u := congrArg Prod.fst heq
    linarith
  · dsimp [sourceCornerMap]
    ring
  · dsimp [sourceCornerMap]
    ring
  · dsimp [sourceCornerMap, targetCornerMap]
    ring
  · dsimp [sourceCornerMap, targetCornerMap]
    ring

/-- For `κ > 0` and `L ≥ 0`, the Lipschitz slope bound `L < √(1 + κ²) - κ` is equivalent to the
Banach contraction inequality `2 * κ * L + L ^ 2 < 1` (for squares `κ = 1`, `L < √2 - 1`). -/
theorem lipschitz_threshold_iff_contraction {κ L : ℝ} (_hκ : 0 < κ) (hL : 0 ≤ L) :
    L < Real.sqrt (1 + κ ^ 2) - κ ↔ 2 * κ * L + L ^ 2 < 1 := by
  have hrad : 0 ≤ 1 + κ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + κ ^ 2) ^ 2 = 1 + κ ^ 2 := Real.sq_sqrt hrad
  have hpos_sum : 0 ≤ L + κ := by linarith
  have hpos_sqrt : 0 ≤ Real.sqrt (1 + κ ^ 2) := Real.sqrt_nonneg _
  constructor
  · intro hlt
    have hlt' : L + κ < Real.sqrt (1 + κ ^ 2) := by linarith
    have hsq_lt : (L + κ) ^ 2 < Real.sqrt (1 + κ ^ 2) ^ 2 := by
      nlinarith
    nlinarith [hsq]
  · intro hcon
    have hsq_lt : (L + κ) ^ 2 < Real.sqrt (1 + κ ^ 2) ^ 2 := by
      nlinarith [hsq]
    have hlt' : L + κ < Real.sqrt (1 + κ ^ 2) := by
      by_contra hnot
      have hge : Real.sqrt (1 + κ ^ 2) ≤ L + κ := le_of_not_gt hnot
      have : Real.sqrt (1 + κ ^ 2) ^ 2 ≤ (L + κ) ^ 2 := by nlinarith
      linarith
    linarith

/-! ## Global Bi-Lipschitz Inversion via Banach Contraction -/

theorem lipschitzWith_of_dist_le_mul {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {φ : α → β} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x y, dist (φ x) (φ y) ≤ C * dist x y) :
    LipschitzWith (Real.toNNReal C) φ := by
  intro x y
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC,
    ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h x y)

theorem prod_abs_fst_le_dist (p q : ℝ × ℝ) : |p.1 - q.1| ≤ dist p q := by
  rw [Prod.dist_eq, Real.dist_eq]
  exact le_max_left _ _

theorem prod_abs_snd_le_dist (p q : ℝ × ℝ) : |p.2 - q.2| ≤ dist p q := by
  rw [Prod.dist_eq, Real.dist_eq]
  exact le_max_right _ _

theorem lipschitzWith_sourceCornerMap {κ : ℝ} (hκ : 0 < κ) {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hf : LipschitzWith L fExt) :
    LipschitzWith (Real.toNNReal (1 + 2 * κ + (L : ℝ) + 2 * κ * (L : ℝ)))
      (sourceCornerMap κ fExt) := by
  have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  refine lipschitzWith_of_dist_le_mul (by positivity) (fun p q => ?_)
  have hp1 : |p.1 - q.1| ≤ dist p q := prod_abs_fst_le_dist p q
  have hp2 : |p.2 - q.2| ≤ dist p q := prod_abs_snd_le_dist p q
  have hκp1 : κ * |p.1 - q.1| ≤ κ * dist p q := mul_le_mul_of_nonneg_left hp1 (le_of_lt hκ)
  have hκp2 : κ * |p.2 - q.2| ≤ κ * dist p q := mul_le_mul_of_nonneg_left hp2 (le_of_lt hκ)
  have hf1 : |fExt p.1 - fExt q.1| ≤ (L : ℝ) * dist p q :=
    (lipschitzWith_abs_sub_le hf p.1 q.1).trans (mul_le_mul_of_nonneg_left hp1 hL)
  have hf2 : |fExt p.2 - fExt q.2| ≤ (L : ℝ) * dist p q :=
    (lipschitzWith_abs_sub_le hf p.2 q.2).trans (mul_le_mul_of_nonneg_left hp2 hL)
  have hκf1 : κ * |fExt p.1 - fExt q.1| ≤ κ * ((L : ℝ) * dist p q) :=
    mul_le_mul_of_nonneg_left hf1 (le_of_lt hκ)
  have hκf2 : κ * |fExt p.2 - fExt q.2| ≤ κ * ((L : ℝ) * dist p q) :=
    mul_le_mul_of_nonneg_left hf2 (le_of_lt hκ)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · dsimp [sourceCornerMap]
    have hrew :
        (p.1 - κ * (fExt p.2 - fExt p.1)) - (q.1 - κ * (fExt q.2 - fExt q.1)) =
          (p.1 - q.1) - κ * (fExt p.2 - fExt q.2) + κ * (fExt p.1 - fExt q.1) := by ring
    rw [hrew]
    have htri :
        |(p.1 - q.1) - κ * (fExt p.2 - fExt q.2) + κ * (fExt p.1 - fExt q.1)| ≤
          |p.1 - q.1| + κ * |fExt p.2 - fExt q.2| + κ * |fExt p.1 - fExt q.1| := by
      calc
        |(p.1 - q.1) - κ * (fExt p.2 - fExt q.2) + κ * (fExt p.1 - fExt q.1)|
            ≤ |(p.1 - q.1) - κ * (fExt p.2 - fExt q.2)| + |κ * (fExt p.1 - fExt q.1)| :=
          abs_add_le _ _
        _ ≤ |p.1 - q.1| + |κ * (fExt p.2 - fExt q.2)| + |κ * (fExt p.1 - fExt q.1)| := by
          linarith [abs_sub (p.1 - q.1) (κ * (fExt p.2 - fExt q.2))]
        _ = |p.1 - q.1| + κ * |fExt p.2 - fExt q.2| + κ * |fExt p.1 - fExt q.1| := by
          rw [abs_mul, abs_mul, abs_of_pos hκ]
    have hd : 0 ≤ dist p q := dist_nonneg
    nlinarith
  · dsimp [sourceCornerMap]
    have hrew :
        (fExt p.1 + κ * (p.2 - p.1)) - (fExt q.1 + κ * (q.2 - q.1)) =
          (fExt p.1 - fExt q.1) + κ * (p.2 - q.2) - κ * (p.1 - q.1) := by ring
    rw [hrew]
    have htri :
        |(fExt p.1 - fExt q.1) + κ * (p.2 - q.2) - κ * (p.1 - q.1)| ≤
          |fExt p.1 - fExt q.1| + κ * |p.2 - q.2| + κ * |p.1 - q.1| := by
      calc
        |(fExt p.1 - fExt q.1) + κ * (p.2 - q.2) - κ * (p.1 - q.1)|
            ≤ |(fExt p.1 - fExt q.1) + κ * (p.2 - q.2)| + |κ * (p.1 - q.1)| :=
          abs_sub _ _
        _ ≤ |fExt p.1 - fExt q.1| + |κ * (p.2 - q.2)| + |κ * (p.1 - q.1)| := by
          linarith [abs_add_le (fExt p.1 - fExt q.1) (κ * (p.2 - q.2))]
        _ = |fExt p.1 - fExt q.1| + κ * |p.2 - q.2| + κ * |p.1 - q.1| := by
          rw [abs_mul, abs_mul, abs_of_pos hκ]
    have hd : 0 ≤ dist p q := dist_nonneg
    have hcub : 0 ≤ κ * ((L : ℝ) * dist p q) := by positivity
    linarith

theorem lipschitzWith_targetCornerMap {κ : ℝ} (hκ : 0 < κ) {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hf : LipschitzWith L fExt) :
    LipschitzWith (Real.toNNReal (1 + 2 * κ + (L : ℝ) + 2 * κ * (L : ℝ)))
      (targetCornerMap κ fExt) := by
  have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  refine lipschitzWith_of_dist_le_mul (by positivity) (fun p q => ?_)
  have hp1 : |p.1 - q.1| ≤ dist p q := prod_abs_fst_le_dist p q
  have hp2 : |p.2 - q.2| ≤ dist p q := prod_abs_snd_le_dist p q
  have hκp1 : κ * |p.1 - q.1| ≤ κ * dist p q := mul_le_mul_of_nonneg_left hp1 (le_of_lt hκ)
  have hκp2 : κ * |p.2 - q.2| ≤ κ * dist p q := mul_le_mul_of_nonneg_left hp2 (le_of_lt hκ)
  have hf1 : |fExt p.1 - fExt q.1| ≤ (L : ℝ) * dist p q :=
    (lipschitzWith_abs_sub_le hf p.1 q.1).trans (mul_le_mul_of_nonneg_left hp1 hL)
  have hf2 : |fExt p.2 - fExt q.2| ≤ (L : ℝ) * dist p q :=
    (lipschitzWith_abs_sub_le hf p.2 q.2).trans (mul_le_mul_of_nonneg_left hp2 hL)
  have hκf1 : κ * |fExt p.1 - fExt q.1| ≤ κ * ((L : ℝ) * dist p q) :=
    mul_le_mul_of_nonneg_left hf1 (le_of_lt hκ)
  have hκf2 : κ * |fExt p.2 - fExt q.2| ≤ κ * ((L : ℝ) * dist p q) :=
    mul_le_mul_of_nonneg_left hf2 (le_of_lt hκ)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · dsimp [targetCornerMap]
    have hrew :
        (p.2 - κ * (fExt p.2 - fExt p.1)) - (q.2 - κ * (fExt q.2 - fExt q.1)) =
          (p.2 - q.2) - κ * (fExt p.2 - fExt q.2) + κ * (fExt p.1 - fExt q.1) := by ring
    rw [hrew]
    have htri :
        |(p.2 - q.2) - κ * (fExt p.2 - fExt q.2) + κ * (fExt p.1 - fExt q.1)| ≤
          |p.2 - q.2| + κ * |fExt p.2 - fExt q.2| + κ * |fExt p.1 - fExt q.1| := by
      calc
        |(p.2 - q.2) - κ * (fExt p.2 - fExt q.2) + κ * (fExt p.1 - fExt q.1)|
            ≤ |(p.2 - q.2) - κ * (fExt p.2 - fExt q.2)| + |κ * (fExt p.1 - fExt q.1)| :=
          abs_add_le _ _
        _ ≤ |p.2 - q.2| + |κ * (fExt p.2 - fExt q.2)| + |κ * (fExt p.1 - fExt q.1)| := by
          linarith [abs_sub (p.2 - q.2) (κ * (fExt p.2 - fExt q.2))]
        _ = |p.2 - q.2| + κ * |fExt p.2 - fExt q.2| + κ * |fExt p.1 - fExt q.1| := by
          rw [abs_mul, abs_mul, abs_of_pos hκ]
    have hd : 0 ≤ dist p q := dist_nonneg
    nlinarith
  · dsimp [targetCornerMap]
    have hrew :
        (fExt p.2 + κ * (p.2 - p.1)) - (fExt q.2 + κ * (q.2 - q.1)) =
          (fExt p.2 - fExt q.2) + κ * (p.2 - q.2) - κ * (p.1 - q.1) := by ring
    rw [hrew]
    have htri :
        |(fExt p.2 - fExt q.2) + κ * (p.2 - q.2) - κ * (p.1 - q.1)| ≤
          |fExt p.2 - fExt q.2| + κ * |p.2 - q.2| + κ * |p.1 - q.1| := by
      calc
        |(fExt p.2 - fExt q.2) + κ * (p.2 - q.2) - κ * (p.1 - q.1)|
            ≤ |(fExt p.2 - fExt q.2) + κ * (p.2 - q.2)| + |κ * (p.1 - q.1)| :=
          abs_sub _ _
        _ ≤ |fExt p.2 - fExt q.2| + |κ * (p.2 - q.2)| + |κ * (p.1 - q.1)| := by
          linarith [abs_add_le (fExt p.2 - fExt q.2) (κ * (p.2 - q.2))]
        _ = |fExt p.2 - fExt q.2| + κ * |p.2 - q.2| + κ * |p.1 - q.1| := by
          rw [abs_mul, abs_mul, abs_of_pos hκ]
    have hd : 0 ≤ dist p q := dist_nonneg
    have hcub : 0 ≤ κ * ((L : ℝ) * dist p q) := by positivity
    linarith

/-- Right base abscissa `u` reconstructed from `t` and a candidate upper-left corner `sy`. -/
def companionRightOfSource (κ : ℝ) (fExt : ℝ → ℝ) (sy : ℝ × ℝ) (t : ℝ) : ℝ :=
  t + (sy.2 - fExt t) / κ

/-- One-dimensional fixed-point operator whose unique fixed point `t` inverts `sourceCornerMap`. -/
def sourceStepMap (κ : ℝ) (fExt : ℝ → ℝ) (sy : ℝ × ℝ) (t : ℝ) : ℝ :=
  sy.1 + κ * (fExt (companionRightOfSource κ fExt sy t) - fExt t)

/-- Contraction factor `2 * κ * L + L ^ 2` packaged as a nonnegative real. -/
def contractionFactor (κ : ℝ) (L : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (2 * κ * (L : ℝ) + (L : ℝ) ^ 2)

theorem coe_contractionFactor {κ : ℝ} (hκ : 0 < κ) (L : ℝ≥0) :
    ((contractionFactor κ L : ℝ≥0) : ℝ) = 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 := by
  have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  exact Real.coe_toNNReal _ (by positivity)

theorem contractingWith_sourceStepMap {κ : ℝ} (hκ : 0 < κ) {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1) (sy : ℝ × ℝ) :
    ContractingWith (contractionFactor κ L) (sourceStepMap κ fExt sy) := by
  have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  have hKlt : contractionFactor κ L < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, coe_contractionFactor hκ L]
    exact hKL
  refine ⟨hKlt, ?_⟩
  dsimp [contractionFactor]
  refine lipschitzWith_of_dist_le_mul (by positivity) (fun t₁ t₂ => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  have hft : |fExt t₁ - fExt t₂| ≤ (L : ℝ) * |t₁ - t₂| :=
    lipschitzWith_abs_sub_le hf t₁ t₂
  have hcomp_diff :
      companionRightOfSource κ fExt sy t₁ - companionRightOfSource κ fExt sy t₂ =
        (t₁ - t₂) - (fExt t₁ - fExt t₂) / κ := by
    dsimp [companionRightOfSource]
    ring
  have hcomp_abs :
      |companionRightOfSource κ fExt sy t₁ - companionRightOfSource κ fExt sy t₂| ≤
        (1 + (L : ℝ) / κ) * |t₁ - t₂| := by
    rw [hcomp_diff]
    calc
      |(t₁ - t₂) - (fExt t₁ - fExt t₂) / κ|
          ≤ |t₁ - t₂| + |(fExt t₁ - fExt t₂) / κ| := abs_sub _ _
      _ = |t₁ - t₂| + |fExt t₁ - fExt t₂| / κ := by rw [abs_div, abs_of_pos hκ]
      _ ≤ |t₁ - t₂| + ((L : ℝ) * |t₁ - t₂|) / κ := by
        gcongr
      _ = (1 + (L : ℝ) / κ) * |t₁ - t₂| := by ring
  have hfu :
      |fExt (companionRightOfSource κ fExt sy t₁) -
          fExt (companionRightOfSource κ fExt sy t₂)| ≤
        (L : ℝ) * (1 + (L : ℝ) / κ) * |t₁ - t₂| := by
    calc
      |fExt (companionRightOfSource κ fExt sy t₁) -
          fExt (companionRightOfSource κ fExt sy t₂)|
          ≤ (L : ℝ) * |companionRightOfSource κ fExt sy t₁ -
              companionRightOfSource κ fExt sy t₂| :=
        lipschitzWith_abs_sub_le hf _ _
      _ ≤ (L : ℝ) * ((1 + (L : ℝ) / κ) * |t₁ - t₂|) :=
        mul_le_mul_of_nonneg_left hcomp_abs hL
      _ = (L : ℝ) * (1 + (L : ℝ) / κ) * |t₁ - t₂| := by ring
  have hstep_diff :
      sourceStepMap κ fExt sy t₁ - sourceStepMap κ fExt sy t₂ =
        κ * ((fExt (companionRightOfSource κ fExt sy t₁) -
            fExt (companionRightOfSource κ fExt sy t₂)) -
          (fExt t₁ - fExt t₂)) := by
    dsimp [sourceStepMap]
    ring
  rw [hstep_diff, abs_mul, abs_of_pos hκ]
  have hsum :
      |(fExt (companionRightOfSource κ fExt sy t₁) -
          fExt (companionRightOfSource κ fExt sy t₂)) -
          (fExt t₁ - fExt t₂)| ≤
        ((L : ℝ) * (1 + (L : ℝ) / κ) + (L : ℝ)) * |t₁ - t₂| := by
    calc
      |(fExt (companionRightOfSource κ fExt sy t₁) -
          fExt (companionRightOfSource κ fExt sy t₂)) -
          (fExt t₁ - fExt t₂)|
          ≤ |fExt (companionRightOfSource κ fExt sy t₁) -
              fExt (companionRightOfSource κ fExt sy t₂)| + |fExt t₁ - fExt t₂| :=
        abs_sub _ _
      _ ≤ (L : ℝ) * (1 + (L : ℝ) / κ) * |t₁ - t₂| + (L : ℝ) * |t₁ - t₂| :=
        add_le_add hfu hft
      _ = ((L : ℝ) * (1 + (L : ℝ) / κ) + (L : ℝ)) * |t₁ - t₂| := by ring
  calc
    κ * |(fExt (companionRightOfSource κ fExt sy t₁) -
          fExt (companionRightOfSource κ fExt sy t₂)) - (fExt t₁ - fExt t₂)|
        ≤ κ * (((L : ℝ) * (1 + (L : ℝ) / κ) + (L : ℝ)) * |t₁ - t₂|) :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt hκ)
    _ = (2 * κ * (L : ℝ) + (L : ℝ) ^ 2) * |t₁ - t₂| := by
      have hκne : κ ≠ 0 := ne_of_gt hκ
      field_simp [hκne]
      ring

/-- Inverse map of `sourceCornerMap` constructed via the Banach fixed point of `sourceStepMap`. -/
def sourceCornerInvMap (κ : ℝ) (L : ℝ≥0) (fExt : ℝ → ℝ)
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (sy : ℝ × ℝ) : ℝ × ℝ :=
  let t := ContractingWith.fixedPoint (sourceStepMap κ fExt sy)
    (contractingWith_sourceStepMap hκ hf hKL sy)
  (t, companionRightOfSource κ fExt sy t)

theorem sourceCornerMap_sourceCornerInvMap {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (sy : ℝ × ℝ) :
    sourceCornerMap κ fExt (sourceCornerInvMap κ L fExt hκ hf hKL sy) = sy := by
  set hcon := contractingWith_sourceStepMap hκ hf hKL sy
  set t := ContractingWith.fixedPoint (sourceStepMap κ fExt sy) hcon
  have hfix : sourceStepMap κ fExt sy t = t := hcon.fixedPoint_isFixedPt
  have hκne : κ ≠ 0 := ne_of_gt hκ
  ext
  · change t - κ * (fExt (companionRightOfSource κ fExt sy t) - fExt t) = sy.1
    dsimp [sourceStepMap] at hfix
    linarith
  · change fExt t + κ * (companionRightOfSource κ fExt sy t - t) = sy.2
    dsimp [companionRightOfSource]
    field_simp [hκne]
    ring

theorem sourceCornerInvMap_sourceCornerMap {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (tu : ℝ × ℝ) :
    sourceCornerInvMap κ L fExt hκ hf hKL (sourceCornerMap κ fExt tu) = tu := by
  set sy := sourceCornerMap κ fExt tu
  set hcon := contractingWith_sourceStepMap hκ hf hKL sy
  have hκne : κ ≠ 0 := ne_of_gt hκ
  have hcomp : companionRightOfSource κ fExt sy tu.1 = tu.2 := by
    dsimp [companionRightOfSource, sy, sourceCornerMap]
    field_simp [hκne]
    ring
  have hfix : Function.IsFixedPt (sourceStepMap κ fExt sy) tu.1 := by
    dsimp [Function.IsFixedPt, sourceStepMap]
    rw [hcomp]
    dsimp [sy, sourceCornerMap]
    ring
  have ht : tu.1 = ContractingWith.fixedPoint (sourceStepMap κ fExt sy) hcon :=
    hcon.fixedPoint_unique hfix
  ext
  · exact ht.symm
  · change companionRightOfSource κ fExt sy
        (ContractingWith.fixedPoint (sourceStepMap κ fExt sy) hcon) = tu.2
    rw [← ht, hcomp]

theorem lipschitzWith_sourceCornerInvMap {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1) :
    ∃ C : ℝ≥0, LipschitzWith C (sourceCornerInvMap κ L fExt hκ hf hKL) := by
  have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  set K : ℝ := 2 * κ * (L : ℝ) + (L : ℝ) ^ 2
  have hKpos : 0 < 1 - K := by linarith
  set Ct : ℝ := (1 + (L : ℝ)) / (1 - K)
  set Cu : ℝ := (1 + (L : ℝ) / κ) * Ct + 1 / κ
  have hCt_nonneg : 0 ≤ Ct := by positivity
  have hCu_nonneg : 0 ≤ Cu := by positivity
  refine ⟨Real.toNNReal (Ct + Cu),
    lipschitzWith_of_dist_le_mul (by positivity) (fun sy₁ sy₂ => ?_)⟩
  set hcon₁ := contractingWith_sourceStepMap hκ hf hKL sy₁
  set hcon₂ := contractingWith_sourceStepMap hκ hf hKL sy₂
  set t₁ := ContractingWith.fixedPoint (sourceStepMap κ fExt sy₁) hcon₁
  set t₂ := ContractingWith.fixedPoint (sourceStepMap κ fExt sy₂) hcon₂
  have hmap_diff : ∀ z : ℝ,
      dist (sourceStepMap κ fExt sy₁ z) (sourceStepMap κ fExt sy₂ z) ≤
        (1 + (L : ℝ)) * dist sy₁ sy₂ := by
    intro z
    rw [Real.dist_eq]
    have hrew :
        sourceStepMap κ fExt sy₁ z - sourceStepMap κ fExt sy₂ z =
          (sy₁.1 - sy₂.1) + κ * (fExt (companionRightOfSource κ fExt sy₁ z) -
            fExt (companionRightOfSource κ fExt sy₂ z)) := by
      dsimp [sourceStepMap]
      ring
    have hcomp_z :
        |companionRightOfSource κ fExt sy₁ z - companionRightOfSource κ fExt sy₂ z| =
          |sy₁.2 - sy₂.2| / κ := by
      have hz : companionRightOfSource κ fExt sy₁ z - companionRightOfSource κ fExt sy₂ z =
          (sy₁.2 - sy₂.2) / κ := by
        dsimp [companionRightOfSource]
        ring
      rw [hz, abs_div, abs_of_pos hκ]
    have hfz :
        |fExt (companionRightOfSource κ fExt sy₁ z) -
            fExt (companionRightOfSource κ fExt sy₂ z)| ≤
          ((L : ℝ) / κ) * dist sy₁ sy₂ := by
      calc
        |fExt (companionRightOfSource κ fExt sy₁ z) -
            fExt (companionRightOfSource κ fExt sy₂ z)|
            ≤ (L : ℝ) * |companionRightOfSource κ fExt sy₁ z -
                companionRightOfSource κ fExt sy₂ z| :=
          lipschitzWith_abs_sub_le hf _ _
        _ = (L : ℝ) * (|sy₁.2 - sy₂.2| / κ) := by rw [hcomp_z]
        _ ≤ (L : ℝ) * (dist sy₁ sy₂ / κ) := by
          gcongr
          exact prod_abs_snd_le_dist sy₁ sy₂
        _ = ((L : ℝ) / κ) * dist sy₁ sy₂ := by ring
    rw [hrew]
    calc
      |(sy₁.1 - sy₂.1) + κ * (fExt (companionRightOfSource κ fExt sy₁ z) -
          fExt (companionRightOfSource κ fExt sy₂ z))|
          ≤ |sy₁.1 - sy₂.1| + |κ * (fExt (companionRightOfSource κ fExt sy₁ z) -
              fExt (companionRightOfSource κ fExt sy₂ z))| := abs_add_le _ _
      _ = |sy₁.1 - sy₂.1| + κ * |fExt (companionRightOfSource κ fExt sy₁ z) -
            fExt (companionRightOfSource κ fExt sy₂ z)| := by
        rw [abs_mul, abs_of_pos hκ]
      _ ≤ dist sy₁ sy₂ + κ * (((L : ℝ) / κ) * dist sy₁ sy₂) := by
        gcongr
        exact prod_abs_fst_le_dist sy₁ sy₂
      _ = (1 + (L : ℝ)) * dist sy₁ sy₂ := by
        have hκne : κ ≠ 0 := ne_of_gt hκ
        field_simp [hκne]
  have ht_dist : dist t₁ t₂ ≤ Ct * dist sy₁ sy₂ := by
    have hfp := hcon₁.fixedPoint_lipschitz_in_map hcon₂ hmap_diff
    rw [coe_contractionFactor hκ L] at hfp
    simpa only [Ct, K, div_mul_eq_mul_div] using hfp
  have ht_abs : |t₁ - t₂| ≤ Ct * dist sy₁ sy₂ := by
    simpa only [Real.dist_eq] using ht_dist
  have hu_abs :
      |companionRightOfSource κ fExt sy₁ t₁ - companionRightOfSource κ fExt sy₂ t₂| ≤
        Cu * dist sy₁ sy₂ := by
    have hrew :
        companionRightOfSource κ fExt sy₁ t₁ - companionRightOfSource κ fExt sy₂ t₂ =
          (t₁ - t₂) - (fExt t₁ - fExt t₂) / κ + (sy₁.2 - sy₂.2) / κ := by
      dsimp [companionRightOfSource]
      ring
    rw [hrew]
    calc
      |(t₁ - t₂) - (fExt t₁ - fExt t₂) / κ + (sy₁.2 - sy₂.2) / κ|
          ≤ |(t₁ - t₂) - (fExt t₁ - fExt t₂) / κ| + |(sy₁.2 - sy₂.2) / κ| := abs_add_le _ _
      _ ≤ |t₁ - t₂| + |(fExt t₁ - fExt t₂) / κ| + |(sy₁.2 - sy₂.2) / κ| := by
        linarith [abs_sub (t₁ - t₂) ((fExt t₁ - fExt t₂) / κ)]
      _ = |t₁ - t₂| + |fExt t₁ - fExt t₂| / κ + |sy₁.2 - sy₂.2| / κ := by
        rw [abs_div, abs_div, abs_of_pos hκ]
      _ ≤ |t₁ - t₂| + ((L : ℝ) * |t₁ - t₂|) / κ + dist sy₁ sy₂ / κ := by
        gcongr
        · exact lipschitzWith_abs_sub_le hf t₁ t₂
        · exact prod_abs_snd_le_dist sy₁ sy₂
      _ = (1 + (L : ℝ) / κ) * |t₁ - t₂| + (1 / κ) * dist sy₁ sy₂ := by ring
      _ ≤ (1 + (L : ℝ) / κ) * (Ct * dist sy₁ sy₂) + (1 / κ) * dist sy₁ sy₂ := by
        gcongr
      _ = Cu * dist sy₁ sy₂ := by
        dsimp [Cu]
        ring
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hd : 0 ≤ dist sy₁ sy₂ := dist_nonneg
  refine max_le ?_ ?_
  · change |t₁ - t₂| ≤ (Ct + Cu) * dist sy₁ sy₂
    nlinarith
  · change |companionRightOfSource κ fExt sy₁ t₁ - companionRightOfSource κ fExt sy₂ t₂| ≤
      (Ct + Cu) * dist sy₁ sy₂
    nlinarith

/-- Global planar homeomorphism `(t, u) ↦ sourceCornerMap κ fExt (t, u)`. -/
def sourceCornerHomeomorph (κ : ℝ) (L : ℝ≥0) (fExt : ℝ → ℝ)
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := sourceCornerMap κ fExt
  invFun := sourceCornerInvMap κ L fExt hκ hf hKL
  left_inv := sourceCornerInvMap_sourceCornerMap hκ hf hKL
  right_inv := sourceCornerMap_sourceCornerInvMap hκ hf hKL
  continuous_toFun := (lipschitzWith_sourceCornerMap hκ hf).continuous
  continuous_invFun := by
    rcases lipschitzWith_sourceCornerInvMap hκ hf hKL with ⟨C, hC⟩
    exact hC.continuous

/-- Left base abscissa `t` reconstructed from `u` and a candidate upper-right corner `XY`. -/
def companionLeftOfTarget (κ : ℝ) (fExt : ℝ → ℝ) (XY : ℝ × ℝ) (u : ℝ) : ℝ :=
  u - (XY.2 - fExt u) / κ

/-- One-dimensional fixed-point operator whose unique fixed point `u` inverts `targetCornerMap`. -/
def targetStepMap (κ : ℝ) (fExt : ℝ → ℝ) (XY : ℝ × ℝ) (u : ℝ) : ℝ :=
  XY.1 + κ * (fExt u - fExt (companionLeftOfTarget κ fExt XY u))

theorem contractingWith_targetStepMap {κ : ℝ} (hκ : 0 < κ) {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1) (XY : ℝ × ℝ) :
    ContractingWith (contractionFactor κ L) (targetStepMap κ fExt XY) := by
  have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  have hKlt : contractionFactor κ L < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, coe_contractionFactor hκ L]
    exact hKL
  refine ⟨hKlt, ?_⟩
  dsimp [contractionFactor]
  refine lipschitzWith_of_dist_le_mul (by positivity) (fun u₁ u₂ => ?_)
  rw [Real.dist_eq, Real.dist_eq]
  have hfu : |fExt u₁ - fExt u₂| ≤ (L : ℝ) * |u₁ - u₂| :=
    lipschitzWith_abs_sub_le hf u₁ u₂
  have hcomp_diff :
      companionLeftOfTarget κ fExt XY u₁ - companionLeftOfTarget κ fExt XY u₂ =
        (u₁ - u₂) + (fExt u₁ - fExt u₂) / κ := by
    dsimp [companionLeftOfTarget]
    ring
  have hcomp_abs :
      |companionLeftOfTarget κ fExt XY u₁ - companionLeftOfTarget κ fExt XY u₂| ≤
        (1 + (L : ℝ) / κ) * |u₁ - u₂| := by
    rw [hcomp_diff]
    calc
      |(u₁ - u₂) + (fExt u₁ - fExt u₂) / κ|
          ≤ |u₁ - u₂| + |(fExt u₁ - fExt u₂) / κ| := abs_add_le _ _
      _ = |u₁ - u₂| + |fExt u₁ - fExt u₂| / κ := by rw [abs_div, abs_of_pos hκ]
      _ ≤ |u₁ - u₂| + ((L : ℝ) * |u₁ - u₂|) / κ := by
        gcongr
      _ = (1 + (L : ℝ) / κ) * |u₁ - u₂| := by ring
  have hft :
      |fExt (companionLeftOfTarget κ fExt XY u₁) -
          fExt (companionLeftOfTarget κ fExt XY u₂)| ≤
        (L : ℝ) * (1 + (L : ℝ) / κ) * |u₁ - u₂| := by
    calc
      |fExt (companionLeftOfTarget κ fExt XY u₁) -
          fExt (companionLeftOfTarget κ fExt XY u₂)|
          ≤ (L : ℝ) * |companionLeftOfTarget κ fExt XY u₁ -
              companionLeftOfTarget κ fExt XY u₂| :=
        lipschitzWith_abs_sub_le hf _ _
      _ ≤ (L : ℝ) * ((1 + (L : ℝ) / κ) * |u₁ - u₂|) :=
        mul_le_mul_of_nonneg_left hcomp_abs hL
      _ = (L : ℝ) * (1 + (L : ℝ) / κ) * |u₁ - u₂| := by ring
  have hstep_diff :
      targetStepMap κ fExt XY u₁ - targetStepMap κ fExt XY u₂ =
        κ * ((fExt u₁ - fExt u₂) -
          (fExt (companionLeftOfTarget κ fExt XY u₁) -
            fExt (companionLeftOfTarget κ fExt XY u₂))) := by
    dsimp [targetStepMap]
    ring
  rw [hstep_diff, abs_mul, abs_of_pos hκ]
  have hsum :
      |(fExt u₁ - fExt u₂) -
          (fExt (companionLeftOfTarget κ fExt XY u₁) -
            fExt (companionLeftOfTarget κ fExt XY u₂))| ≤
        ((L : ℝ) + (L : ℝ) * (1 + (L : ℝ) / κ)) * |u₁ - u₂| := by
    calc
      |(fExt u₁ - fExt u₂) -
          (fExt (companionLeftOfTarget κ fExt XY u₁) -
            fExt (companionLeftOfTarget κ fExt XY u₂))|
          ≤ |fExt u₁ - fExt u₂| +
              |fExt (companionLeftOfTarget κ fExt XY u₁) -
                fExt (companionLeftOfTarget κ fExt XY u₂)| :=
        abs_sub _ _
      _ ≤ (L : ℝ) * |u₁ - u₂| + (L : ℝ) * (1 + (L : ℝ) / κ) * |u₁ - u₂| :=
        add_le_add hfu hft
      _ = ((L : ℝ) + (L : ℝ) * (1 + (L : ℝ) / κ)) * |u₁ - u₂| := by ring
  calc
    κ * |(fExt u₁ - fExt u₂) -
          (fExt (companionLeftOfTarget κ fExt XY u₁) -
            fExt (companionLeftOfTarget κ fExt XY u₂))|
        ≤ κ * (((L : ℝ) + (L : ℝ) * (1 + (L : ℝ) / κ)) * |u₁ - u₂|) :=
      mul_le_mul_of_nonneg_left hsum (le_of_lt hκ)
    _ = (2 * κ * (L : ℝ) + (L : ℝ) ^ 2) * |u₁ - u₂| := by
      have hκne : κ ≠ 0 := ne_of_gt hκ
      field_simp [hκne]
      ring

/-- Inverse map of `targetCornerMap` constructed via the Banach fixed point of `targetStepMap`. -/
def targetCornerInvMap (κ : ℝ) (L : ℝ≥0) (fExt : ℝ → ℝ)
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (XY : ℝ × ℝ) : ℝ × ℝ :=
  let u := ContractingWith.fixedPoint (targetStepMap κ fExt XY)
    (contractingWith_targetStepMap hκ hf hKL XY)
  (companionLeftOfTarget κ fExt XY u, u)

theorem targetCornerMap_targetCornerInvMap {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (XY : ℝ × ℝ) :
    targetCornerMap κ fExt (targetCornerInvMap κ L fExt hκ hf hKL XY) = XY := by
  set hcon := contractingWith_targetStepMap hκ hf hKL XY
  set u := ContractingWith.fixedPoint (targetStepMap κ fExt XY) hcon
  have hfix : targetStepMap κ fExt XY u = u := hcon.fixedPoint_isFixedPt
  have hκne : κ ≠ 0 := ne_of_gt hκ
  ext
  · change u - κ * (fExt u - fExt (companionLeftOfTarget κ fExt XY u)) = XY.1
    dsimp [targetStepMap] at hfix
    linarith
  · change fExt u + κ * (u - companionLeftOfTarget κ fExt XY u) = XY.2
    dsimp [companionLeftOfTarget]
    field_simp [hκne]
    ring

theorem targetCornerInvMap_targetCornerMap {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (tu : ℝ × ℝ) :
    targetCornerInvMap κ L fExt hκ hf hKL (targetCornerMap κ fExt tu) = tu := by
  set XY := targetCornerMap κ fExt tu
  set hcon := contractingWith_targetStepMap hκ hf hKL XY
  have hκne : κ ≠ 0 := ne_of_gt hκ
  have hcomp : companionLeftOfTarget κ fExt XY tu.2 = tu.1 := by
    dsimp [companionLeftOfTarget, XY, targetCornerMap]
    field_simp [hκne]
    ring
  have hfix : Function.IsFixedPt (targetStepMap κ fExt XY) tu.2 := by
    dsimp [Function.IsFixedPt, targetStepMap]
    rw [hcomp]
    dsimp [XY, targetCornerMap]
    ring
  have hu : tu.2 = ContractingWith.fixedPoint (targetStepMap κ fExt XY) hcon :=
    hcon.fixedPoint_unique hfix
  ext
  · change companionLeftOfTarget κ fExt XY
        (ContractingWith.fixedPoint (targetStepMap κ fExt XY) hcon) = tu.1
    rw [← hu, hcomp]
  · exact hu.symm

theorem lipschitzWith_targetCornerInvMap {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1) :
    ∃ C : ℝ≥0, LipschitzWith C (targetCornerInvMap κ L fExt hκ hf hKL) := by
  have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  set K : ℝ := 2 * κ * (L : ℝ) + (L : ℝ) ^ 2
  have hKpos : 0 < 1 - K := by linarith
  set Cu : ℝ := (1 + (L : ℝ)) / (1 - K)
  set Ct : ℝ := (1 + (L : ℝ) / κ) * Cu + 1 / κ
  have hCu_nonneg : 0 ≤ Cu := by positivity
  have hCt_nonneg : 0 ≤ Ct := by positivity
  refine ⟨Real.toNNReal (Ct + Cu),
    lipschitzWith_of_dist_le_mul (by positivity) (fun XY₁ XY₂ => ?_)⟩
  set hcon₁ := contractingWith_targetStepMap hκ hf hKL XY₁
  set hcon₂ := contractingWith_targetStepMap hκ hf hKL XY₂
  set u₁ := ContractingWith.fixedPoint (targetStepMap κ fExt XY₁) hcon₁
  set u₂ := ContractingWith.fixedPoint (targetStepMap κ fExt XY₂) hcon₂
  have hmap_diff : ∀ z : ℝ,
      dist (targetStepMap κ fExt XY₁ z) (targetStepMap κ fExt XY₂ z) ≤
        (1 + (L : ℝ)) * dist XY₁ XY₂ := by
    intro z
    rw [Real.dist_eq]
    have hrew :
        targetStepMap κ fExt XY₁ z - targetStepMap κ fExt XY₂ z =
          (XY₁.1 - XY₂.1) - κ * (fExt (companionLeftOfTarget κ fExt XY₁ z) -
            fExt (companionLeftOfTarget κ fExt XY₂ z)) := by
      dsimp [targetStepMap]
      ring
    have hcomp_z :
        |companionLeftOfTarget κ fExt XY₁ z - companionLeftOfTarget κ fExt XY₂ z| =
          |XY₁.2 - XY₂.2| / κ := by
      have hz : companionLeftOfTarget κ fExt XY₁ z - companionLeftOfTarget κ fExt XY₂ z =
          -(XY₁.2 - XY₂.2) / κ := by
        dsimp [companionLeftOfTarget]
        ring
      rw [hz, neg_div, abs_neg, abs_div, abs_of_pos hκ]
    have hfz :
        |fExt (companionLeftOfTarget κ fExt XY₁ z) -
            fExt (companionLeftOfTarget κ fExt XY₂ z)| ≤
          ((L : ℝ) / κ) * dist XY₁ XY₂ := by
      calc
        |fExt (companionLeftOfTarget κ fExt XY₁ z) -
            fExt (companionLeftOfTarget κ fExt XY₂ z)|
            ≤ (L : ℝ) * |companionLeftOfTarget κ fExt XY₁ z -
                companionLeftOfTarget κ fExt XY₂ z| :=
          lipschitzWith_abs_sub_le hf _ _
        _ = (L : ℝ) * (|XY₁.2 - XY₂.2| / κ) := by rw [hcomp_z]
        _ ≤ (L : ℝ) * (dist XY₁ XY₂ / κ) := by
          gcongr
          exact prod_abs_snd_le_dist XY₁ XY₂
        _ = ((L : ℝ) / κ) * dist XY₁ XY₂ := by ring
    rw [hrew]
    calc
      |(XY₁.1 - XY₂.1) - κ * (fExt (companionLeftOfTarget κ fExt XY₁ z) -
          fExt (companionLeftOfTarget κ fExt XY₂ z))|
          ≤ |XY₁.1 - XY₂.1| + |κ * (fExt (companionLeftOfTarget κ fExt XY₁ z) -
              fExt (companionLeftOfTarget κ fExt XY₂ z))| := abs_sub _ _
      _ = |XY₁.1 - XY₂.1| + κ * |fExt (companionLeftOfTarget κ fExt XY₁ z) -
            fExt (companionLeftOfTarget κ fExt XY₂ z)| := by
        rw [abs_mul, abs_of_pos hκ]
      _ ≤ dist XY₁ XY₂ + κ * (((L : ℝ) / κ) * dist XY₁ XY₂) := by
        gcongr
        exact prod_abs_fst_le_dist XY₁ XY₂
      _ = (1 + (L : ℝ)) * dist XY₁ XY₂ := by
        have hκne : κ ≠ 0 := ne_of_gt hκ
        field_simp [hκne]
  have hu_dist : dist u₁ u₂ ≤ Cu * dist XY₁ XY₂ := by
    have hfp := hcon₁.fixedPoint_lipschitz_in_map hcon₂ hmap_diff
    rw [coe_contractionFactor hκ L] at hfp
    simpa only [Cu, K, div_mul_eq_mul_div] using hfp
  have hu_abs : |u₁ - u₂| ≤ Cu * dist XY₁ XY₂ := by
    simpa only [Real.dist_eq] using hu_dist
  have ht_abs :
      |companionLeftOfTarget κ fExt XY₁ u₁ - companionLeftOfTarget κ fExt XY₂ u₂| ≤
        Ct * dist XY₁ XY₂ := by
    have hrew :
        companionLeftOfTarget κ fExt XY₁ u₁ - companionLeftOfTarget κ fExt XY₂ u₂ =
          (u₁ - u₂) + (fExt u₁ - fExt u₂) / κ - (XY₁.2 - XY₂.2) / κ := by
      dsimp [companionLeftOfTarget]
      ring
    rw [hrew]
    calc
      |(u₁ - u₂) + (fExt u₁ - fExt u₂) / κ - (XY₁.2 - XY₂.2) / κ|
          ≤ |(u₁ - u₂) + (fExt u₁ - fExt u₂) / κ| + |(XY₁.2 - XY₂.2) / κ| := abs_sub _ _
      _ ≤ |u₁ - u₂| + |(fExt u₁ - fExt u₂) / κ| + |(XY₁.2 - XY₂.2) / κ| := by
        linarith [abs_add_le (u₁ - u₂) ((fExt u₁ - fExt u₂) / κ)]
      _ = |u₁ - u₂| + |fExt u₁ - fExt u₂| / κ + |XY₁.2 - XY₂.2| / κ := by
        rw [abs_div, abs_div, abs_of_pos hκ]
      _ ≤ |u₁ - u₂| + ((L : ℝ) * |u₁ - u₂|) / κ + dist XY₁ XY₂ / κ := by
        gcongr
        · exact lipschitzWith_abs_sub_le hf u₁ u₂
        · exact prod_abs_snd_le_dist XY₁ XY₂
      _ = (1 + (L : ℝ) / κ) * |u₁ - u₂| + (1 / κ) * dist XY₁ XY₂ := by ring
      _ ≤ (1 + (L : ℝ) / κ) * (Cu * dist XY₁ XY₂) + (1 / κ) * dist XY₁ XY₂ := by
        gcongr
      _ = Ct * dist XY₁ XY₂ := by
        dsimp [Ct]
        ring
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hd : 0 ≤ dist XY₁ XY₂ := dist_nonneg
  refine max_le ?_ ?_
  · change |companionLeftOfTarget κ fExt XY₁ u₁ - companionLeftOfTarget κ fExt XY₂ u₂| ≤
      (Ct + Cu) * dist XY₁ XY₂
    nlinarith
  · change |u₁ - u₂| ≤ (Ct + Cu) * dist XY₁ XY₂
    nlinarith

/-- Global planar homeomorphism `(t, u) ↦ targetCornerMap κ fExt (t, u)`. -/
def targetCornerHomeomorph (κ : ℝ) (L : ℝ≥0) (fExt : ℝ → ℝ)
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := targetCornerMap κ fExt
  invFun := targetCornerInvMap κ L fExt hκ hf hKL
  left_inv := targetCornerInvMap_targetCornerMap hκ hf hKL
  right_inv := targetCornerMap_targetCornerInvMap hκ hf hKL
  continuous_toFun := (lipschitzWith_targetCornerMap hκ hf).continuous
  continuous_invFun := by
    rcases lipschitzWith_targetCornerInvMap hκ hf hKL with ⟨C, hC⟩
    exact hC.continuous

/-- The corner-transport homeomorphism `𝒯 = targetCornerMap ∘ sourceCornerMap⁻¹` on `ℝ × ℝ`,
mapping a candidate upper-left corner `pLeft` to the forced upper-right corner `pTop` of the
unique `κ`-rectangle resting on the graph of `fExt`. -/
def cornerTransportHomeomorph (κ : ℝ) (L : ℝ≥0) (fExt : ℝ → ℝ)
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (sourceCornerHomeomorph κ L fExt hκ hf hKL).symm.trans
    (targetCornerHomeomorph κ L fExt hκ hf hKL)

theorem lipschitzWith_cornerTransportHomeomorph {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1) :
    ∃ C : ℝ≥0, LipschitzWith C (cornerTransportHomeomorph κ L fExt hκ hf hKL) := by
  rcases lipschitzWith_sourceCornerInvMap hκ hf hKL with ⟨Cs, hCs⟩
  exact ⟨_, (lipschitzWith_targetCornerMap hκ hf).comp hCs⟩

theorem lipschitzWith_cornerTransportHomeomorph_symm {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1) :
    ∃ C : ℝ≥0, LipschitzWith C (cornerTransportHomeomorph κ L fExt hκ hf hKL).symm := by
  rcases lipschitzWith_targetCornerInvMap hκ hf hKL with ⟨Ct, hCt⟩
  exact ⟨_, (lipschitzWith_sourceCornerMap hκ hf).comp hCt⟩

/-! ## Epigraph Invariance and Zero-Spillout Interior Localization -/

theorem sourceCornerMap_diagonal (κ : ℝ) (fExt : ℝ → ℝ) (x : ℝ) :
    sourceCornerMap κ fExt (x, x) = (x, fExt x) := by
  ext <;> dsimp [sourceCornerMap] <;> ring

theorem targetCornerMap_diagonal (κ : ℝ) (fExt : ℝ → ℝ) (x : ℝ) :
    targetCornerMap κ fExt (x, x) = (x, fExt x) := by
  ext <;> dsimp [targetCornerMap] <;> ring

theorem cornerTransport_fixes_graph {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1) (x : ℝ) :
    cornerTransportHomeomorph κ L fExt hκ hf hKL (x, fExt x) = (x, fExt x) := by
  have hinv :
      sourceCornerInvMap κ L fExt hκ hf hKL (x, fExt x) = (x, x) := by
    rw [← sourceCornerMap_diagonal κ fExt x]
    exact sourceCornerInvMap_sourceCornerMap hκ hf hKL (x, x)
  change targetCornerMap κ fExt (sourceCornerInvMap κ L fExt hκ hf hKL (x, fExt x)) = (x, fExt x)
  rw [hinv, targetCornerMap_diagonal]

theorem sourceCornerMap_above_graph_iff {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (tu : ℝ × ℝ) :
    fExt (sourceCornerMap κ fExt tu).1 < (sourceCornerMap κ fExt tu).2 ↔ tu.1 < tu.2 := by
  have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  have hLsq : (L : ℝ) ^ 2 < 1 := by nlinarith
  set s := (sourceCornerMap κ fExt tu).1
  have hst : |s - tu.1| ≤ κ * (L : ℝ) * |tu.2 - tu.1| := by
    have hs_diff : s - tu.1 = -κ * (fExt tu.2 - fExt tu.1) := by
      dsimp [s, sourceCornerMap]
      ring
    rw [hs_diff, neg_mul, abs_neg, abs_mul, abs_of_pos hκ]
    calc
      κ * |fExt tu.2 - fExt tu.1| ≤ κ * ((L : ℝ) * |tu.2 - tu.1|) :=
        mul_le_mul_of_nonneg_left (lipschitzWith_abs_sub_le hf tu.2 tu.1) (le_of_lt hκ)
      _ = κ * (L : ℝ) * |tu.2 - tu.1| := by ring
  have hfs : |fExt s - fExt tu.1| ≤ κ * (L : ℝ) ^ 2 * |tu.2 - tu.1| := by
    calc
      |fExt s - fExt tu.1| ≤ (L : ℝ) * |s - tu.1| := lipschitzWith_abs_sub_le hf s tu.1
      _ ≤ (L : ℝ) * (κ * (L : ℝ) * |tu.2 - tu.1|) := mul_le_mul_of_nonneg_left hst hL
      _ = κ * (L : ℝ) ^ 2 * |tu.2 - tu.1| := by ring
  have hfs_bounds := abs_le.mp hfs
  change fExt s < fExt tu.1 + κ * (tu.2 - tu.1) ↔ tu.1 < tu.2
  constructor
  · intro hlt
    by_contra hnot
    have hge : tu.2 ≤ tu.1 := le_of_not_gt hnot
    have habs : |tu.2 - tu.1| = tu.1 - tu.2 := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs] at hfs_bounds
    have hpos : 0 ≤ κ * (1 - (L : ℝ) ^ 2) * (tu.1 - tu.2) := by
      have : 0 ≤ 1 - (L : ℝ) ^ 2 := by linarith
      have : 0 ≤ tu.1 - tu.2 := by linarith
      positivity
    linarith [hfs_bounds.1]
  · intro hlt
    have habs : |tu.2 - tu.1| = tu.2 - tu.1 := abs_of_pos (by linarith)
    rw [habs] at hfs_bounds
    have hpos : 0 < κ * (1 - (L : ℝ) ^ 2) * (tu.2 - tu.1) := by
      have : 0 < 1 - (L : ℝ) ^ 2 := by linarith
      have : 0 < tu.2 - tu.1 := by linarith
      positivity
    linarith [hfs_bounds.2]

theorem targetCornerMap_above_graph_iff {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (tu : ℝ × ℝ) :
    fExt (targetCornerMap κ fExt tu).1 < (targetCornerMap κ fExt tu).2 ↔ tu.1 < tu.2 := by
  have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
  have hLsq : (L : ℝ) ^ 2 < 1 := by nlinarith
  set X := (targetCornerMap κ fExt tu).1
  have hXu : |X - tu.2| ≤ κ * (L : ℝ) * |tu.2 - tu.1| := by
    have hX_diff : X - tu.2 = -κ * (fExt tu.2 - fExt tu.1) := by
      dsimp [X, targetCornerMap]
      ring
    rw [hX_diff, neg_mul, abs_neg, abs_mul, abs_of_pos hκ]
    calc
      κ * |fExt tu.2 - fExt tu.1| ≤ κ * ((L : ℝ) * |tu.2 - tu.1|) :=
        mul_le_mul_of_nonneg_left (lipschitzWith_abs_sub_le hf tu.2 tu.1) (le_of_lt hκ)
      _ = κ * (L : ℝ) * |tu.2 - tu.1| := by ring
  have hfX : |fExt X - fExt tu.2| ≤ κ * (L : ℝ) ^ 2 * |tu.2 - tu.1| := by
    calc
      |fExt X - fExt tu.2| ≤ (L : ℝ) * |X - tu.2| := lipschitzWith_abs_sub_le hf X tu.2
      _ ≤ (L : ℝ) * (κ * (L : ℝ) * |tu.2 - tu.1|) := mul_le_mul_of_nonneg_left hXu hL
      _ = κ * (L : ℝ) ^ 2 * |tu.2 - tu.1| := by ring
  have hfX_bounds := abs_le.mp hfX
  change fExt X < fExt tu.2 + κ * (tu.2 - tu.1) ↔ tu.1 < tu.2
  constructor
  · intro hlt
    by_contra hnot
    have hge : tu.2 ≤ tu.1 := le_of_not_gt hnot
    have habs : |tu.2 - tu.1| = tu.1 - tu.2 := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs] at hfX_bounds
    have hpos : 0 ≤ κ * (1 - (L : ℝ) ^ 2) * (tu.1 - tu.2) := by
      have : 0 ≤ 1 - (L : ℝ) ^ 2 := by linarith
      have : 0 ≤ tu.1 - tu.2 := by linarith
      positivity
    linarith [hfX_bounds.1]
  · intro hlt
    have habs : |tu.2 - tu.1| = tu.2 - tu.1 := abs_of_pos (by linarith)
    rw [habs] at hfX_bounds
    have hpos : 0 < κ * (1 - (L : ℝ) ^ 2) * (tu.2 - tu.1) := by
      have : 0 < 1 - (L : ℝ) ^ 2 := by linarith
      have : 0 < tu.2 - tu.1 := by linarith
      positivity
    linarith [hfX_bounds.2]

theorem cornerTransport_above_graph_iff {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (p : ℝ × ℝ) :
    fExt (cornerTransportHomeomorph κ L fExt hκ hf hKL p).1 <
        (cornerTransportHomeomorph κ L fExt hκ hf hKL p).2 ↔
      fExt p.1 < p.2 := by
  set tu := (sourceCornerHomeomorph κ L fExt hκ hf hKL).symm p
  have hsrc : sourceCornerMap κ fExt tu = p :=
    (sourceCornerHomeomorph κ L fExt hκ hf hKL).apply_symm_apply p
  change fExt (targetCornerMap κ fExt tu).1 < (targetCornerMap κ fExt tu).2 ↔ fExt p.1 < p.2
  rw [targetCornerMap_above_graph_iff hκ hf hKL tu,
    ← sourceCornerMap_above_graph_iff hκ hf hKL tu, hsrc]

/-- **Zero-Spillout Localization Lemma**: Under `f a = f b = 0`, `0 ≤ f` on `[a, b]`, and
`g a = g b = 0`, any interior abscissa `s ∈ (a, b)` with `f s < g s` whose transported upper-right
corner `pTop = 𝒯(s, g s)` lands on the extended graph `y = gExt x` produces a nondegenerate
positively oriented `κ`-rectangle whose base corners lie strictly in `OpenGraphArc a b f` and whose
top corners lie strictly in `OpenGraphArc a b g`. -/
theorem all_corners_strictly_interior_of_transport_match
    {a b κ : ℝ} {L : ℝ≥0} {f g : ℝ → ℝ}
    (hab : a < b) (hκ : 0 < κ)
    (hf_lip : LipschitzOnWith L f (Set.Icc a b))
    (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (hfa : f a = 0) (hfb : f b = 0)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hga : g a = 0) (hgb : g b = 0)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hfg_s : f s < g s)
    (hmatch :
      zeroExtend a b g
          (cornerTransportHomeomorph κ L (zeroExtend a b f) hκ
            (lipschitzWith_zeroExtend (le_of_lt hab) hf_lip) hKL (s, g s)).1 =
        (cornerTransportHomeomorph κ L (zeroExtend a b f) hκ
          (lipschitzWith_zeroExtend (le_of_lt hab) hf_lip) hKL (s, g s)).2) :
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ OpenGraphArc a b f ∧
      pRight ∈ OpenGraphArc a b f ∧
      pTop ∈ OpenGraphArc a b g ∧
      pLeft ∈ OpenGraphArc a b g ∧
      IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft := by
  set fExt := zeroExtend a b f
  set gExt := zeroExtend a b g
  have hfExt_lip : LipschitzWith L fExt := lipschitzWith_zeroExtend (le_of_lt hab) hf_lip
  have hfExt_nonneg : ∀ x : ℝ, 0 ≤ fExt x := zeroExtend_nonneg (le_of_lt hab) hf_nonneg
  set srcH := sourceCornerHomeomorph κ L fExt hκ hfExt_lip hKL
  set tu := srcH.symm (s, g s)
  set t := tu.1
  set u := tu.2
  have hsrc : sourceCornerMap κ fExt (t, u) = (s, g s) := srcH.apply_symm_apply (s, g s)
  have hs_eq : t - κ * (fExt u - fExt t) = s := congrArg Prod.fst hsrc
  set pTop := cornerTransportHomeomorph κ L fExt hκ hfExt_lip hKL (s, g s)
  have hpTop_eq : pTop = targetCornerMap κ fExt (t, u) := rfl
  have hX_eq : pTop.1 = u - κ * (fExt u - fExt t) := by
    rw [hpTop_eq]
    rfl
  have hY_eq : pTop.2 = fExt u + κ * (u - t) := by
    rw [hpTop_eq]
    rfl
  have hfs_lt : fExt s < g s := by
    have hs_icc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
    simpa only [fExt, zeroExtend_eq_self f hs_icc] using hfg_s
  have htu : t < u := by
    have hiff := sourceCornerMap_above_graph_iff hκ hfExt_lip hKL (t, u)
    rw [hsrc] at hiff
    exact hiff.mp hfs_lt
  have hY_pos : 0 < pTop.2 := by
    rw [hY_eq]
    have hfu_nn : 0 ≤ fExt u := hfExt_nonneg u
    have hdiff_pos : 0 < u - t := by linarith
    have hprod_pos : 0 < κ * (u - t) := mul_pos hκ hdiff_pos
    linarith
  have hgX_pos : 0 < gExt pTop.1 := by
    change 0 < zeroExtend a b g pTop.1
    linarith [hmatch]
  have hX_gt_a : a < pTop.1 := by
    by_contra hnot
    have hle : pTop.1 ≤ a := le_of_not_gt hnot
    have hzero : gExt pTop.1 = 0 := zeroExtend_of_le_left (le_of_lt hab) hga hle
    linarith
  have hX_lt_b : pTop.1 < b := by
    by_contra hnot
    have hge : b ≤ pTop.1 := le_of_not_gt hnot
    have hzero : gExt pTop.1 = 0 := zeroExtend_of_right_le (le_of_lt hab) hgb hge
    linarith
  have hat : a < t := by
    by_contra hnot
    have hle : t ≤ a := le_of_not_gt hnot
    have hft_zero : fExt t = 0 := zeroExtend_of_le_left (le_of_lt hab) hfa hle
    have hfu_nn : 0 ≤ fExt u := hfExt_nonneg u
    have hprod_nn : 0 ≤ κ * fExt u := mul_nonneg (le_of_lt hκ) hfu_nn
    rw [hft_zero, sub_zero] at hs_eq
    linarith [hs.1, hs_eq]
  have hub : u < b := by
    by_contra hnot
    have hge : b ≤ u := le_of_not_gt hnot
    have hfu_zero : fExt u = 0 := zeroExtend_of_right_le (le_of_lt hab) hfb hge
    have hft_nn : 0 ≤ fExt t := hfExt_nonneg t
    have hprod_nn : 0 ≤ κ * fExt t := mul_nonneg (le_of_lt hκ) hft_nn
    rw [hfu_zero, zero_sub, mul_neg] at hX_eq
    linarith [hX_lt_b, hX_eq]
  have ht_mem : t ∈ Set.Ioo a b := ⟨hat, lt_trans htu hub⟩
  have hu_mem : u ∈ Set.Ioo a b := ⟨lt_trans hat htu, hub⟩
  have hX_mem : pTop.1 ∈ Set.Ioo a b := ⟨hX_gt_a, hX_lt_b⟩
  have hft_eq : fExt t = f t := zeroExtend_eq_self f (Set.Ioo_subset_Icc_self ht_mem)
  have hfu_eq : fExt u = f u := zeroExtend_eq_self f (Set.Ioo_subset_Icc_self hu_mem)
  have hgX_eq : gExt pTop.1 = g pTop.1 :=
    zeroExtend_eq_self g (Set.Ioo_subset_Icc_self hX_mem)
  refine ⟨(t, f t), (u, f u), pTop, (s, g s), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨t, ht_mem, rfl⟩
  · exact ⟨u, hu_mem, rfl⟩
  · refine ⟨pTop.1, hX_mem, ?_⟩
    ext
    · rfl
    · change g pTop.1 = pTop.2
      rw [← hgX_eq]
      exact hmatch
  · exact ⟨s, hs, rfl⟩
  · have hrect := rectangle_of_ordered_pair hκ fExt htu
    rw [hft_eq, hfu_eq] at hrect
    simpa only [hpTop_eq, hsrc] using hrect

end TruthMines.InscribedSquareRoughOverLipschitz

end
