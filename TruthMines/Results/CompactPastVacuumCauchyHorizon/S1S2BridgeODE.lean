module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.ODEInterface
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.Order.IntermediateValue

/-!
# Elementary 1D Warped-Product Vacuum Bridge on `(S¹ × S²) \ {p_*}`

Constructs `s1s2PuncturedBridge3 : PuncturedBridgePackage3` on a smooth connected Hausdorff
second-countable two-chart 3-manifold `S ≅ (S¹ × S²) \ {p_*}` bridging the solid-torus flat-Misner
core `(misner3MetricBilin, misner3SecondBilin)` (`K = +dz²`) to a punctured South-Pole flat-Kasner
collar `(euclidBilin3, flatKasnerBilin3)` (`K = 2(dx² + dy²) - dz²`) on `{X ∈ Vec3 | 0 < ‖X‖ < 7}`
via a linear 1D warped-product ODE `B''(w) = s(w)(2 - s(w)) B(w)` with `p(w) = 1 - s(w)` and
`q(w) = s(w)` (for which the 3D momentum constraint vanishes algebraically).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

open Set Filter Topology Bundle Finset Metric
open scoped Manifold ContDiff Real BigOperators NNReal
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

local notation "I₃" => 𝓘(ℝ, Vec3)

/-! ### 1. Smooth 1D Warped-Product Linear ODE `B''(w) = s(w)(2 - s(w)) B(w)` and IVT Shooting -/

private lemma contDiff_smoothTransition : ContDiff ℝ ∞ Real.smoothTransition :=
  contDiff_infty.mpr fun k => (Real.smoothTransition.contDiff (n := k))

private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s => (f s) ^ 2) (2 * f x * f') x := by
  simpa only [sq] using (hf.fun_mul hf).congr_deriv (by ring)

private lemma eq_endpoints_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt g 0 t) {t : ℝ} (ht : t ∈ Icc a b) :
    g t = g a ∧ g t = g b := by
  have hcont : ContinuousOn g (Icc a b) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Icc a b)) :=
    fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn g (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
  have hanti : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  exact ⟨le_antisymm (hanti ha_mem ht ht.1) (hmono ha_mem ht ht.1),
    le_antisymm (hmono ht hb_mem ht.2) (hanti ht hb_mem ht.2)⟩

/-- Smooth positive clamp equal to `c` for `x ≤ c` and `x` for `x ≥ 2c`, bounded below by `c`. -/
def bridgeClampPos (c x : ℝ) : ℝ :=
  c + Real.smoothTransition ((x - c) / c) * (x - c)

lemma contDiff_bridgeClampPos (c : ℝ) : ContDiff ℝ ∞ (bridgeClampPos c) := by
  unfold bridgeClampPos
  have hlin : ContDiff ℝ ∞ (fun x : ℝ => (x - c) / c) :=
    (contDiff_id.sub contDiff_const).div_const c
  exact contDiff_const.add
    ((contDiff_smoothTransition.comp hlin).mul (contDiff_id.sub contDiff_const))

lemma le_bridgeClampPos {c : ℝ} (hc : 0 < c) (x : ℝ) : c ≤ bridgeClampPos c x := by
  unfold bridgeClampPos
  rcases le_or_gt x c with hle | hgt
  · have hnp : (x - c) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    rw [Real.smoothTransition.zero_of_nonpos hnp, zero_mul, add_zero]
  · have hnn : 0 ≤ Real.smoothTransition ((x - c) / c) * (x - c) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
    linarith

lemma bridgeClampPos_eq_of_le {c x : ℝ} (hc : 0 < c) (hx : x ≤ c) :
    bridgeClampPos c x = c := by
  unfold bridgeClampPos
  have hnp : (x - c) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
  rw [Real.smoothTransition.zero_of_nonpos hnp, zero_mul, add_zero]

lemma bridgeClampPos_eq_self {c x : ℝ} (hc : 0 < c) (hx : 2 * c ≤ x) :
    bridgeClampPos c x = x := by
  unfold bridgeClampPos
  have h1 : 1 ≤ (x - c) / c := by rw [one_le_div hc]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, one_mul]
  ring

/-- Smooth 1D box bump equal to `1` on `[a₁, b₁]` and `0` outside `(a₀, b₀)`. -/
def bridgeBox1D (a0 a1 b1 b0 x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a0) / (a1 - a0)) *
    Real.smoothTransition ((b0 - x) / (b0 - b1))

lemma contDiff_bridgeBox1D (a0 a1 b1 b0 : ℝ) :
    ContDiff ℝ ∞ (bridgeBox1D a0 a1 b1 b0) := by
  unfold bridgeBox1D
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => (x - a0) / (a1 - a0)) :=
    (contDiff_id.sub contDiff_const).div_const _
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => (b0 - x) / (b0 - b1)) :=
    (contDiff_const.sub contDiff_id).div_const _
  exact (contDiff_smoothTransition.comp h1).mul
    (contDiff_smoothTransition.comp h2)

lemma bridgeBox1D_bounds (a0 a1 b1 b0 x : ℝ) :
    0 ≤ bridgeBox1D a0 a1 b1 b0 x ∧ bridgeBox1D a0 a1 b1 b0 x ≤ 1 := by
  unfold bridgeBox1D
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  calc Real.smoothTransition ((x - a0) / (a1 - a0)) *
        Real.smoothTransition ((b0 - x) / (b0 - b1))
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := mul_one 1

lemma bridgeBox1D_eq_one {a0 a1 b1 b0 x : ℝ}
    (ha : a0 < a1) (hb : b1 < b0) (hx1 : a1 ≤ x) (hx2 : x ≤ b1) :
    bridgeBox1D a0 a1 b1 b0 x = 1 := by
  unfold bridgeBox1D
  have h1 : 1 ≤ (x - a0) / (a1 - a0) := by rw [one_le_div (by linarith)]; linarith
  have h2 : 1 ≤ (b0 - x) / (b0 - b1) := by rw [one_le_div (by linarith)]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

lemma bridgeBox1D_eq_zero_of_le {a0 a1 b1 b0 x : ℝ}
    (ha : a0 < a1) (hx : x ≤ a0) :
    bridgeBox1D a0 a1 b1 b0 x = 0 := by
  unfold bridgeBox1D
  have h1 : (x - a0) / (a1 - a0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

lemma bridgeBox1D_eq_zero_of_ge {a0 a1 b1 b0 x : ℝ}
    (hb : b1 < b0) (hx : b0 ≤ x) :
    bridgeBox1D a0 a1 b1 b0 x = 0 := by
  unfold bridgeBox1D
  have h2 : (b0 - x) / (b0 - b1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

/-- Parameterized 1D extrinsic-curvature profile `s(a, w)` transitioning from `0` (on `w ≤ 1000`)
to `2` (on `w ≥ 1000.25`), with a fixed downward-bending lobe on `[1000.01, 1000.09]` and a
tunable braking lobe (`a ∈ [0, 1]`) on `[1000.09, 1000.25]`. -/
def bridgeSFn (a w : ℝ) : ℝ :=
  2 * Real.smoothTransition (100 * (w - 1000)) +
    (1 / 4 : ℝ) * bridgeBox1D (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) w -
    a * bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w

/-- Potential `f(a, w) = s(a, w) * (2 - s(a, w))` appearing in `B''(w) = f(a, w) B(w)`. -/
def bridgeFFn (a w : ℝ) : ℝ :=
  bridgeSFn a w * (2 - bridgeSFn a w)

lemma contDiff_bridgeSFn (a : ℝ) : ContDiff ℝ ∞ (bridgeSFn a) := by
  unfold bridgeSFn
  have h0 : ContDiff ℝ ∞ (fun w : ℝ => 100 * (w - 1000)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact ((contDiff_const.mul (contDiff_smoothTransition.comp h0)).add
    (contDiff_const.mul (contDiff_bridgeBox1D _ _ _ _))).sub
    (contDiff_const.mul (contDiff_bridgeBox1D _ _ _ _))

lemma contDiff_bridgeFFn (a : ℝ) : ContDiff ℝ ∞ (bridgeFFn a) :=
  (contDiff_bridgeSFn a).mul (contDiff_const.sub (contDiff_bridgeSFn a))

lemma bridgeSFn_eq_zero_of_le (a : ℝ) {w : ℝ} (hw : w ≤ 1000) :
    bridgeSFn a w = 0 := by
  unfold bridgeSFn
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    bridgeBox1D_eq_zero_of_le (by norm_num) (by linarith),
    bridgeBox1D_eq_zero_of_le (by norm_num) (by linarith)]
  ring

lemma bridgeSFn_eq_two_of_ge (a : ℝ) {w : ℝ} (hw : (100025 / 100 : ℝ) ≤ w) :
    bridgeSFn a w = 2 := by
  unfold bridgeSFn
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    bridgeBox1D_eq_zero_of_ge (by norm_num) (by linarith),
    bridgeBox1D_eq_zero_of_ge (by norm_num) hw]
  ring

lemma bridgeFFn_eq_zero_of_le (a : ℝ) {w : ℝ} (hw : w ≤ 1000) :
    bridgeFFn a w = 0 := by
  unfold bridgeFFn; rw [bridgeSFn_eq_zero_of_le a hw]; ring

lemma bridgeFFn_eq_zero_of_ge (a : ℝ) {w : ℝ} (hw : (100025 / 100 : ℝ) ≤ w) :
    bridgeFFn a w = 0 := by
  unfold bridgeFFn; rw [bridgeSFn_eq_two_of_ge a hw]; ring

lemma bridgeFFn_abs_le_one {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    |bridgeFFn a w| ≤ 1 := by
  have hb1 := bridgeBox1D_bounds (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) w
  have hb2 := bridgeBox1D_bounds (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w
  have hst0 := Real.smoothTransition.nonneg (100 * (w - 1000))
  have hst1 := Real.smoothTransition.le_one (100 * (w - 1000))
  have hs_bounds : 0 ≤ bridgeSFn a w ∧ bridgeSFn a w ≤ (9 / 4 : ℝ) := by
    rcases le_or_gt w (100001 / 100 : ℝ) with hw1 | hw1
    · have h1z : bridgeBox1D (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) w = 0 :=
        bridgeBox1D_eq_zero_of_le (by norm_num) hw1
      have h2z : bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w = 0 :=
        bridgeBox1D_eq_zero_of_le (by norm_num) (by linarith)
      unfold bridgeSFn
      rw [h1z, h2z]
      exact ⟨by linarith, by linarith⟩
    · have hst_one : Real.smoothTransition (100 * (w - 1000)) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      rcases le_or_gt w (100009 / 100 : ℝ) with hw2 | hw2
      · have h2z : bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w = 0 :=
          bridgeBox1D_eq_zero_of_le (by norm_num) hw2
        unfold bridgeSFn
        rw [hst_one, h2z]
        exact ⟨by linarith, by linarith⟩
      · have h1z : bridgeBox1D (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) w = 0 :=
          bridgeBox1D_eq_zero_of_ge (by norm_num) hw2.le
        unfold bridgeSFn
        rw [hst_one, h1z]
        have hab2_nn : 0 ≤ a * bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w :=
          mul_nonneg ha.1 hb2.1
        have hab2_le : a * bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w ≤ 1 := by
          calc a * bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w
              ≤ 1 * 1 := mul_le_mul ha.2 hb2.2 hb2.1 zero_le_one
            _ = 1 := mul_one 1
        exact ⟨by linarith, by linarith⟩
  rw [abs_le]
  unfold bridgeFFn
  have hsq : 0 ≤ (bridgeSFn a w - 1) ^ 2 := sq_nonneg _
  exact ⟨by nlinarith [hs_bounds.1, hs_bounds.2], by nlinarith⟩

lemma bridgeFFn_sub_le (a b w : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |bridgeFFn a w - bridgeFFn b w| ≤ 5 * |a - b| := by
  have hb1 := bridgeBox1D_bounds (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) w
  have hb2 := bridgeBox1D_bounds (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w
  have hst0 := Real.smoothTransition.nonneg (100 * (w - 1000))
  have hst1 := Real.smoothTransition.le_one (100 * (w - 1000))
  have hs_diff : |bridgeSFn a w - bridgeSFn b w| ≤ |a - b| := by
    have hdiff : bridgeSFn a w - bridgeSFn b w =
        -(a - b) * bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w := by
      unfold bridgeSFn; ring
    rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hb2.1]
    calc |a - b| * bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w
        ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left hb2.2 (abs_nonneg _)
      _ = |a - b| := mul_one _
  have hs_sum : |2 - bridgeSFn a w - bridgeSFn b w| ≤ 5 := by
    have hsa : -1 ≤ bridgeSFn a w ∧ bridgeSFn a w ≤ 3 := by
      unfold bridgeSFn
      have : 0 ≤ a * bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w :=
        mul_nonneg ha.1 hb2.1
      have : a * bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w ≤ 1 := by
        nlinarith [ha.2, hb2.2]
      exact ⟨by linarith, by linarith⟩
    have hsb : -1 ≤ bridgeSFn b w ∧ bridgeSFn b w ≤ 3 := by
      unfold bridgeSFn
      have : 0 ≤ b * bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w :=
        mul_nonneg hb.1 hb2.1
      have : b * bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) w ≤ 1 := by
        nlinarith [hb.2, hb2.2]
      exact ⟨by linarith, by linarith⟩
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hfac : bridgeFFn a w - bridgeFFn b w =
      (bridgeSFn a w - bridgeSFn b w) * (2 - bridgeSFn a w - bridgeSFn b w) := by
    unfold bridgeFFn; ring
  rw [hfac, abs_mul]
  calc |bridgeSFn a w - bridgeSFn b w| * |2 - bridgeSFn a w - bridgeSFn b w|
      ≤ |a - b| * 5 := mul_le_mul hs_diff hs_sum (abs_nonneg _) (abs_nonneg _)
    _ = 5 * |a - b| := by ring

/-- 2D linear ODE vector field `(b, v) ↦ (v, f(a, w) * b)` on `ℝ × ℝ`. -/
def bridgeVecField (a : ℝ) (w : ℝ) (Y : ℝ × ℝ) : ℝ × ℝ :=
  (Y.2, bridgeFFn a w * Y.1)

lemma exists_bridge_slab_solution {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ Y : ℝ → ℝ × ℝ, Y 1000 = (1000, 1) ∧
      ∀ w ∈ Icc (1999 / 2 : ℝ) (2001 / 2 : ℝ),
        HasDerivWithinAt Y (bridgeVecField a w (Y w))
          (Icc (1999 / 2 : ℝ) (2001 / 2 : ℝ)) w := by
  have hmem0 : (1000 : ℝ) ∈ Icc (1999 / 2 : ℝ) (2001 / 2 : ℝ) := by norm_num
  have hpl : IsPicardLindelof (bridgeVecField a) ⟨1000, hmem0⟩ (1000, 1) 5000 0 6100 1 :=
    { lipschitzOnWith := fun w _ => by
        refine LipschitzWith.lipschitzOnWith ?_
        rw [lipschitzWith_iff_norm_sub_le]
        intro Y₁ Y₂
        simp only [bridgeVecField, NNReal.coe_one, one_mul, Prod.norm_def]
        refine max_le (le_max_right _ _) ?_
        have hf := bridgeFFn_abs_le_one ha w
        have hsub : bridgeFFn a w * Y₁.1 - bridgeFFn a w * Y₂.1 =
            bridgeFFn a w * (Y₁.1 - Y₂.1) := by ring
        change |bridgeFFn a w * Y₁.1 - bridgeFFn a w * Y₂.1| ≤ max |Y₁.1 - Y₂.1| |Y₁.2 - Y₂.2|
        rw [hsub, abs_mul]
        calc |bridgeFFn a w| * |Y₁.1 - Y₂.1|
            ≤ 1 * |Y₁.1 - Y₂.1| := mul_le_mul_of_nonneg_right hf (abs_nonneg _)
          _ = |Y₁.1 - Y₂.1| := one_mul _
          _ ≤ max |Y₁.1 - Y₂.1| |Y₁.2 - Y₂.2| := le_max_left _ _
      continuousOn := fun Y _ =>
        (continuous_const.prodMk ((contDiff_bridgeFFn a).continuous.mul continuous_const)).continuousOn
      norm_le := fun w _ Y hY => by
        rw [mem_closedBall, dist_eq_norm] at hY
        have hY_norm : ‖Y‖ ≤ 6001 := by
          have h0 : ‖((1000 : ℝ), (1 : ℝ))‖ ≤ 1001 := by
            simp only [Prod.norm_def, Real.norm_eq_abs]; norm_num
          have htri : ‖Y‖ ≤ ‖((1000 : ℝ), (1 : ℝ))‖ + ‖Y - ((1000 : ℝ), (1 : ℝ))‖ := by
            simpa using norm_add_le ((1000 : ℝ), (1 : ℝ)) (Y - ((1000 : ℝ), (1 : ℝ)))
          have hY' : ‖Y - ((1000 : ℝ), (1 : ℝ))‖ ≤ 5000 := hY
          linarith
        simp only [bridgeVecField, NNReal.coe_ofNat, Prod.norm_def, Real.norm_eq_abs] at hY_norm ⊢
        refine max_le ((le_max_right _ _).trans (by linarith)) ?_
        rw [abs_mul]
        calc |bridgeFFn a w| * |Y.1|
            ≤ 1 * |Y.1| := mul_le_mul_of_nonneg_right (bridgeFFn_abs_le_one ha w) (abs_nonneg _)
          _ = |Y.1| := one_mul _
          _ ≤ 6100 := (le_max_left _ _).trans (by linarith)
      mul_max_le := by
        norm_num }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

def bridgeSol (a : ℝ) : ℝ → ℝ × ℝ :=
  if ha : a ∈ Icc (0 : ℝ) 1 then (exists_bridge_slab_solution ha).choose
  else fun w => (w, 1)

lemma bridgeSol_init {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    bridgeSol a 1000 = (1000, 1) := by
  unfold bridgeSol; simp only [ha, ↓reduceDIte]; exact (exists_bridge_slab_solution ha).choose_spec.1

lemma bridgeSol_hasDerivWithinAt {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {w : ℝ} (hw : w ∈ Icc (1999 / 2 : ℝ) (2001 / 2 : ℝ)) :
    HasDerivWithinAt (bridgeSol a) (bridgeVecField a w (bridgeSol a w))
      (Icc (1999 / 2 : ℝ) (2001 / 2 : ℝ)) w := by
  have h := (exists_bridge_slab_solution ha).choose_spec.2 w hw
  have heq : bridgeSol a = (exists_bridge_slab_solution ha).choose := by
    unfold bridgeSol; simp only [ha, ↓reduceDIte]
  rwa [heq]

lemma bridgeSol_hasDerivAt {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {w : ℝ} (hw : w ∈ Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ)) :
    HasDerivAt (bridgeSol a) (bridgeVecField a w (bridgeSol a w)) w :=
  (bridgeSol_hasDerivWithinAt ha ⟨hw.1.le, hw.2.le⟩).hasDerivAt (Icc_mem_nhds hw.1 hw.2)

lemma bridgeSol_contDiffOn {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (bridgeSol a) (Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ)) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    change ContDiffOn ℝ 0 (bridgeSol a) (Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ))
    rw [contDiffOn_zero]
    exact fun w hw => (bridgeSol_hasDerivAt ha hw).continuousAt.continuousWithinAt
  | succ m ih =>
    have hcd : ContDiffOn ℝ ((m : ℕ) + 1 : ℕ∞ω) (bridgeSol a)
        (Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ)) := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun w hw => (bridgeSol_hasDerivAt ha hw).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
      have hcd_m : ContDiffOn ℝ (m : ℕ∞ω) (bridgeSol a) (Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ)) := by
        exact_mod_cast ih
      have hrhs : ContDiffOn ℝ (m : ℕ∞ω)
          (fun w => ((bridgeSol a w).2, bridgeFFn a w * (bridgeSol a w).1))
          (Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ)) :=
        (contDiff_snd.comp_contDiffOn hcd_m).prodMk
          (((contDiff_bridgeFFn a).contDiffOn.of_le (by simp)).mul
            (contDiff_fst.comp_contDiffOn hcd_m))
      refine hrhs.congr fun w hw => ?_
      exact (bridgeSol_hasDerivAt ha hw).deriv
    exact_mod_cast hcd

lemma bridgeSol_fst_hasDerivAt {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {w : ℝ} (hw : w ∈ Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ)) :
    HasDerivAt (fun x => (bridgeSol a x).1) (bridgeSol a w).2 w :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt w (bridgeSol_hasDerivAt ha hw)

lemma bridgeSol_snd_hasDerivAt {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {w : ℝ} (hw : w ∈ Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ)) :
    HasDerivAt (fun x => (bridgeSol a x).2) (bridgeFFn a w * (bridgeSol a w).1) w :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt w (bridgeSol_hasDerivAt ha hw)

/-- Lyapunov energy enclosure on `[1000, 1000.25]`: `|(bridgeSol a w).2| ≤ 1415` and
`640 ≤ (bridgeSol a w).1 ≤ 1360` for all `a ∈ [0, 1]`. -/
lemma bridgeSol_bounds_on_window {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (w : ℝ) (hw : w ∈ Icc (1000 : ℝ) (100025 / 100 : ℝ)) :
    |(bridgeSol a w).2| ≤ 1415 ∧
    640 ≤ (bridgeSol a w).1 ∧ (bridgeSol a w).1 ≤ 1360 := by
  have hsub_oo : Icc (1000 : ℝ) (100025 / 100 : ℝ) ⊆ Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let E : ℝ → ℝ := fun x =>
    Real.exp (-2 * (x - 1000)) * (((bridgeSol a x).1) ^ 2 + ((bridgeSol a x).2) ^ 2)
  have hEd : ∀ x ∈ Icc (1000 : ℝ) (100025 / 100 : ℝ),
      HasDerivAt E
        (Real.exp (-2 * (x - 1000)) *
          (-2 * (((bridgeSol a x).1) ^ 2 + ((bridgeSol a x).2) ^ 2) +
            2 * (1 + bridgeFFn a x) * (bridgeSol a x).1 * (bridgeSol a x).2)) x := by
    intro x hx
    have hxoo := hsub_oo hx
    have h1 := bridgeSol_fst_hasDerivAt ha hxoo
    have h2 := bridgeSol_snd_hasDerivAt ha hxoo
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * (s - 1000)))
        (Real.exp (-2 * (x - 1000)) * (-2)) x := by
      have hl : HasDerivAt (fun s : ℝ => -2 * (s - 1000)) (-2) x := by
        simpa using ((hasDerivAt_id x).sub_const (1000 : ℝ)).const_mul (-2 : ℝ)
      exact hl.exp
    have hsq : HasDerivAt (fun s : ℝ => ((bridgeSol a s).1) ^ 2 + ((bridgeSol a s).2) ^ 2)
        (2 * (bridgeSol a x).1 * (bridgeSol a x).2 +
          2 * (bridgeSol a x).2 * (bridgeFFn a x * (bridgeSol a x).1)) x := by
      have hp1 : HasDerivAt (fun s : ℝ => ((bridgeSol a s).1) ^ 2)
          (2 * (bridgeSol a x).1 * (bridgeSol a x).2) x := by
        exact hasDerivAt_sq h1
      have hp2 : HasDerivAt (fun s : ℝ => ((bridgeSol a s).2) ^ 2)
          (2 * (bridgeSol a x).2 * (bridgeFFn a x * (bridgeSol a x).1)) x := by
        exact hasDerivAt_sq h2
      exact hp1.add hp2
    convert hexp.mul hsq using 1
    ring
  have hanti : AntitoneOn E (Icc (1000 : ℝ) (100025 / 100 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hEd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hEd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxc := interior_subset hx
      rw [(hEd x hxc).deriv]
      have hf := abs_le.mp (bridgeFFn_abs_le_one ha x)
      have hexp_pos := Real.exp_pos (-2 * (x - 1000))
      have hquad : -2 * (((bridgeSol a x).1) ^ 2 + ((bridgeSol a x).2) ^ 2) +
          2 * (1 + bridgeFFn a x) * (bridgeSol a x).1 * (bridgeSol a x).2 =
          -(1 + bridgeFFn a x) * ((bridgeSol a x).1 - (bridgeSol a x).2) ^ 2 -
            (1 - bridgeFFn a x) * (((bridgeSol a x).1) ^ 2 + ((bridgeSol a x).2) ^ 2) := by
        ring
      rw [hquad]
      have hneg : -(1 + bridgeFFn a x) * ((bridgeSol a x).1 - (bridgeSol a x).2) ^ 2 -
          (1 - bridgeFFn a x) * (((bridgeSol a x).1) ^ 2 + ((bridgeSol a x).2) ^ 2) ≤ 0 := by
        nlinarith [hf.1, hf.2, sq_nonneg ((bridgeSol a x).1 - (bridgeSol a x).2),
          sq_nonneg (bridgeSol a x).1, sq_nonneg (bridgeSol a x).2]
      exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hneg
  have hEw : E w ≤ E 1000 :=
    hanti ⟨le_rfl, by norm_num⟩ hw hw.1
  have hE0 : E 1000 = 1000001 := by
    dsimp only [E]
    rw [bridgeSol_init ha]
    norm_num
  have hexp_lo : (1 / 2 : ℝ) ≤ Real.exp (-2 * (w - 1000)) := by
    have h1 := Real.add_one_le_exp (-2 * (w - 1000))
    linarith [hw.2]
  have hsum_le : ((bridgeSol a w).1) ^ 2 + ((bridgeSol a w).2) ^ 2 ≤ 2000002 := by
    have hnn : 0 ≤ ((bridgeSol a w).1) ^ 2 + ((bridgeSol a w).2) ^ 2 := by positivity
    have hmul : (1 / 2 : ℝ) * (((bridgeSol a w).1) ^ 2 + ((bridgeSol a w).2) ^ 2) ≤ E w :=
      mul_le_mul_of_nonneg_right hexp_lo hnn
    linarith
  have hv_abs : |(bridgeSol a w).2| ≤ 1415 := by
    have hv_sq : |(bridgeSol a w).2| ^ 2 ≤ 1415 ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (bridgeSol a w).1]
    nlinarith [abs_nonneg (bridgeSol a w).2]
  -- Repeat `|(bridgeSol a t).2| ≤ 1415` on `[1000, w]` and apply MVT to `(bridgeSol a ·).1`.
  have hv_on : ∀ t ∈ Icc (1000 : ℝ) w, |(bridgeSol a t).2| ≤ 1415 := by
    intro t ht
    have ht_win : t ∈ Icc (1000 : ℝ) (100025 / 100 : ℝ) := ⟨ht.1, ht.2.trans hw.2⟩
    have hEt : E t ≤ E 1000 := hanti ⟨le_rfl, by norm_num⟩ ht_win ht.1
    have hexp_t : (1 / 2 : ℝ) ≤ Real.exp (-2 * (t - 1000)) := by
      have h1 := Real.add_one_le_exp (-2 * (t - 1000))
      linarith [ht_win.2]
    have hsum_t : ((bridgeSol a t).1) ^ 2 + ((bridgeSol a t).2) ^ 2 ≤ 2000002 := by
      have hnn : 0 ≤ ((bridgeSol a t).1) ^ 2 + ((bridgeSol a t).2) ^ 2 := by positivity
      have hmul : (1 / 2 : ℝ) * (((bridgeSol a t).1) ^ 2 + ((bridgeSol a t).2) ^ 2) ≤ E t :=
        mul_le_mul_of_nonneg_right hexp_t hnn
      linarith
    have hv_sq : |(bridgeSol a t).2| ^ 2 ≤ 1415 ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (bridgeSol a t).1]
    nlinarith [abs_nonneg (bridgeSol a t).2]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => (bridgeSol a t).1)
    (f' := fun t => (bridgeSol a t).2)
    (C := 1415) (s := Icc (1000 : ℝ) w)
    (fun t ht => (bridgeSol_fst_hasDerivAt ha (hsub_oo ⟨ht.1, ht.2.trans hw.2⟩)).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hv_on t ht)
    (convex_Icc _ _) ⟨le_rfl, hw.1⟩ ⟨hw.1, le_rfl⟩
  simp only [Real.norm_eq_abs, bridgeSol_init ha] at hmvt
  have habs_w : |w - 1000| = w - 1000 := abs_of_nonneg (by linarith [hw.1])
  rw [habs_w] at hmvt
  have hb_diff := abs_le.mp hmvt
  refine ⟨hv_abs, by linarith [hw.2], by linarith [hw.2]⟩

/-- Endpoint shooting signs: `(bridgeSol 0 1000.25).2 ≤ -7` and `29 ≤ (bridgeSol 1 1000.25).2`. -/
lemma bridgeSol_endpoint_signs :
    (bridgeSol 0 (100025 / 100 : ℝ)).2 ≤ -7 ∧
    29 ≤ (bridgeSol 1 (100025 / 100 : ℝ)).2 := by
  have hsub_oo : ∀ {u v : ℝ}, (1000 : ℝ) ≤ u → v ≤ (100025 / 100 : ℝ) →
      Icc u v ⊆ Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ) :=
    fun hu hv x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- Helper for `v(v_hi) - v(v_lo)` upper/lower bounds from `f * b` bounds on `[u, v]`.
  have hv_upper : ∀ (a u v M : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
      (hu : (1000 : ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ (100025 / 100 : ℝ)),
      (∀ x ∈ Ioo u v, bridgeFFn a x * (bridgeSol a x).1 ≤ M) →
      (bridgeSol a v).2 ≤ (bridgeSol a u).2 + M * (v - u) := by
    intro a u v M ha hu huv hv hM
    let g : ℝ → ℝ := fun x => (bridgeSol a x).2 - M * x
    have hgd : ∀ x ∈ Icc u v, HasDerivAt g (bridgeFFn a x * (bridgeSol a x).1 - M) x :=
      fun x hx => (bridgeSol_snd_hasDerivAt ha (hsub_oo hu hv hx)).sub
        (((hasDerivAt_id x).const_mul M).congr_deriv (mul_one M))
    have hanti : AntitoneOn g (Icc u v) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u v)
      · exact fun x hx => (hgd x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hgd x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hgd x ⟨hx.1.le, hx.2.le⟩).deriv]
        linarith [hM x hx]
    have hle := hanti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    dsimp only [g] at hle
    linarith
  have hv_lower : ∀ (a u v m : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
      (hu : (1000 : ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ (100025 / 100 : ℝ)),
      (∀ x ∈ Ioo u v, m ≤ bridgeFFn a x * (bridgeSol a x).1) →
      (bridgeSol a u).2 + m * (v - u) ≤ (bridgeSol a v).2 := by
    intro a u v m ha hu huv hv hm
    let g : ℝ → ℝ := fun x => (bridgeSol a x).2 - m * x
    have hgd : ∀ x ∈ Icc u v, HasDerivAt g (bridgeFFn a x * (bridgeSol a x).1 - m) x :=
      fun x hx => (bridgeSol_snd_hasDerivAt ha (hsub_oo hu hv hx)).sub
        (((hasDerivAt_id x).const_mul m).congr_deriv (mul_one m))
    have hmono : MonotoneOn g (Icc u v) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc u v)
      · exact fun x hx => (hgd x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hgd x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hgd x ⟨hx.1.le, hx.2.le⟩).deriv]
        linarith [hm x hx]
    have hle := hmono ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    dsimp only [g] at hle
    linarith
  -- Common bound on `[1000, 1000.09]` for any `a ∈ [0, 1]`.
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h_at_09_hi : ∀ a ∈ Icc (0 : ℝ) 1, (bridgeSol a (100009 / 100 : ℝ)).2 ≤ -7 := by
    intro a ha
    have h01 : (bridgeSol a (100001 / 100 : ℝ)).2 ≤ (73 / 5 : ℝ) := by
      have h := hv_upper a 1000 (100001 / 100) 1360 ha le_rfl (by norm_num) (by norm_num)
        fun x hx => by
          have hb := bridgeSol_bounds_on_window ha x ⟨hx.1.le, by linarith [hx.2]⟩
          have hf := (abs_le.mp (bridgeFFn_abs_le_one ha x)).2
          nlinarith [hb.2.1, hb.2.2]
      rw [bridgeSol_init ha] at h
      linarith
    have h02 : (bridgeSol a (100002 / 100 : ℝ)).2 ≤ (73 / 5 : ℝ) := by
      have h := hv_upper a (100001 / 100) (100002 / 100) 0 ha (by norm_num) (by norm_num) (by norm_num)
        fun x hx => by
          have hb := bridgeSol_bounds_on_window ha x ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hst1 : Real.smoothTransition (100 * (x - 1000)) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith [hx.1])
          have h2z : bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) x = 0 :=
            bridgeBox1D_eq_zero_of_le (by norm_num) (by linarith [hx.2])
          have hb1 := bridgeBox1D_bounds (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) x
          have hs_ge2 : 2 ≤ bridgeSFn a x := by
            unfold bridgeSFn; rw [hst1, h2z]; linarith [hb1.1]
          have hf_np : bridgeFFn a x ≤ 0 := by
            unfold bridgeFFn; nlinarith
          exact mul_nonpos_of_nonpos_of_nonneg hf_np (by linarith [hb.2.1])
      linarith
    have h08 : (bridgeSol a (100008 / 100 : ℝ)).2 ≤ -7 := by
      have h := hv_upper a (100002 / 100) (100008 / 100) (-360) ha (by norm_num) (by norm_num) (by norm_num)
        fun x hx => by
          have hb := bridgeSol_bounds_on_window ha x ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hst1 : Real.smoothTransition (100 * (x - 1000)) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith [hx.1])
          have hb1_one : bridgeBox1D (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) x = 1 :=
            bridgeBox1D_eq_one (by norm_num) (by norm_num) hx.1.le hx.2.le
          have h2z : bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) x = 0 :=
            bridgeBox1D_eq_zero_of_le (by norm_num) (by linarith [hx.2])
          have hs_val : bridgeSFn a x = (9 / 4 : ℝ) := by
            unfold bridgeSFn; rw [hst1, hb1_one, h2z]; ring
          have hf_val : bridgeFFn a x = -(9 / 16 : ℝ) := by
            unfold bridgeFFn; rw [hs_val]; norm_num
          rw [hf_val]
          linarith [hb.2.1]
      linarith
    have h09 := hv_upper a (100008 / 100) (100009 / 100) 0 ha (by norm_num) (by norm_num) (by norm_num)
      fun x hx => by
        have hb := bridgeSol_bounds_on_window ha x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hst1 : Real.smoothTransition (100 * (x - 1000)) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith [hx.1])
        have h2z : bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) x = 0 :=
          bridgeBox1D_eq_zero_of_le (by norm_num) hx.2.le
        have hb1 := bridgeBox1D_bounds (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) x
        have hs_ge2 : 2 ≤ bridgeSFn a x := by
          unfold bridgeSFn; rw [hst1, h2z]; linarith [hb1.1]
        have hf_np : bridgeFFn a x ≤ 0 := by
          unfold bridgeFFn; nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg hf_np (by linarith [hb.2.1])
    linarith
  refine ⟨?_, ?_⟩
  · -- Case `a = 0`: `bridgeFFn 0 x = 0` on `(1000.09, 1000.25)`.
    have h25 := hv_upper 0 (100009 / 100) (100025 / 100) 0 h0_mem (by norm_num) (by norm_num) le_rfl
      fun x hx => by
        have hst1 : Real.smoothTransition (100 * (x - 1000)) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith [hx.1])
        have h1z : bridgeBox1D (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) x = 0 :=
          bridgeBox1D_eq_zero_of_ge (by norm_num) hx.1.le
        have hs_val : bridgeSFn 0 x = 2 := by
          unfold bridgeSFn; rw [hst1, h1z]; ring
        have hf_val : bridgeFFn 0 x = 0 := by
          unfold bridgeFFn; rw [hs_val]; ring
        rw [hf_val, zero_mul]
    linarith [h_at_09_hi 0 h0_mem]
  · -- Case `a = 1`: lower bound through `[1000, 1000.01]`, `[1000.01, 1000.09]`, `[1000.09, 1000.25]`.
    have h01_lo : 1 ≤ (bridgeSol 1 (100001 / 100 : ℝ)).2 := by
      have h := hv_lower 1 1000 (100001 / 100) 0 h1_mem le_rfl (by norm_num) (by norm_num)
        fun x hx => by
          have hb := bridgeSol_bounds_on_window h1_mem x ⟨hx.1.le, by linarith [hx.2]⟩
          have h1z : bridgeBox1D (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) x = 0 :=
            bridgeBox1D_eq_zero_of_le (by norm_num) hx.2.le
          have h2z : bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) x = 0 :=
            bridgeBox1D_eq_zero_of_le (by norm_num) (by linarith [hx.2])
          have hst0 := Real.smoothTransition.nonneg (100 * (x - 1000))
          have hst1 := Real.smoothTransition.le_one (100 * (x - 1000))
          have hs_02 : 0 ≤ bridgeSFn 1 x ∧ bridgeSFn 1 x ≤ 2 := by
            unfold bridgeSFn; rw [h1z, h2z]; exact ⟨by linarith, by linarith⟩
          have hf_nn : 0 ≤ bridgeFFn 1 x := by
            unfold bridgeFFn; exact mul_nonneg hs_02.1 (by linarith [hs_02.2])
          exact mul_nonneg hf_nn (by linarith [hb.2.1])
      rw [bridgeSol_init h1_mem] at h
      linarith
    have h09_lo : (-301 / 5 : ℝ) ≤ (bridgeSol 1 (100009 / 100 : ℝ)).2 := by
      have h := hv_lower 1 (100001 / 100) (100009 / 100) (-765) h1_mem (by norm_num) (by norm_num) (by norm_num)
        fun x hx => by
          have hb := bridgeSol_bounds_on_window h1_mem x ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hst1 : Real.smoothTransition (100 * (x - 1000)) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith [hx.1])
          have h2z : bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) x = 0 :=
            bridgeBox1D_eq_zero_of_le (by norm_num) hx.2.le
          have hb1 := bridgeBox1D_bounds (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) x
          have hs_29 : 2 ≤ bridgeSFn 1 x ∧ bridgeSFn 1 x ≤ (9 / 4 : ℝ) := by
            unfold bridgeSFn; rw [hst1, h2z]; exact ⟨by linarith [hb1.1], by linarith [hb1.2]⟩
          have hf_lo : -(9 / 16 : ℝ) ≤ bridgeFFn 1 x := by
            unfold bridgeFFn; nlinarith [hs_29.1, hs_29.2]
          have hf_np : bridgeFFn 1 x ≤ 0 := by
            unfold bridgeFFn; nlinarith [hs_29.1]
          nlinarith [hb.2.1, hb.2.2]
      linarith
    have h10_lo : (-301 / 5 : ℝ) ≤ (bridgeSol 1 (100010 / 100 : ℝ)).2 := by
      have h := hv_lower 1 (100009 / 100) (100010 / 100) 0 h1_mem (by norm_num) (by norm_num) (by norm_num)
        fun x hx => by
          have hb := bridgeSol_bounds_on_window h1_mem x ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hst1 : Real.smoothTransition (100 * (x - 1000)) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith [hx.1])
          have h1z : bridgeBox1D (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) x = 0 :=
            bridgeBox1D_eq_zero_of_ge (by norm_num) hx.1.le
          have hb2 := bridgeBox1D_bounds (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) x
          have hs_12 : 1 ≤ bridgeSFn 1 x ∧ bridgeSFn 1 x ≤ 2 := by
            unfold bridgeSFn; rw [hst1, h1z]; exact ⟨by linarith [hb2.2], by linarith [hb2.1]⟩
          have hf_nn : 0 ≤ bridgeFFn 1 x := by
            unfold bridgeFFn; nlinarith [hs_12.1, hs_12.2]
          exact mul_nonneg hf_nn (by linarith [hb.2.1])
      linarith
    have h24_lo : (147 / 5 : ℝ) ≤ (bridgeSol 1 (100024 / 100 : ℝ)).2 := by
      have h := hv_lower 1 (100010 / 100) (100024 / 100) 640 h1_mem (by norm_num) (by norm_num) (by norm_num)
        fun x hx => by
          have hb := bridgeSol_bounds_on_window h1_mem x ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hst1 : Real.smoothTransition (100 * (x - 1000)) = 1 :=
            Real.smoothTransition.one_of_one_le (by linarith [hx.1])
          have h1z : bridgeBox1D (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) x = 0 :=
            bridgeBox1D_eq_zero_of_ge (by norm_num) (by linarith [hx.1])
          have hb2_one : bridgeBox1D (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) x = 1 :=
            bridgeBox1D_eq_one (by norm_num) (by norm_num) hx.1.le hx.2.le
          have hs_val : bridgeSFn 1 x = 1 := by
            unfold bridgeSFn; rw [hst1, h1z, hb2_one]; ring
          have hf_val : bridgeFFn 1 x = 1 := by
            unfold bridgeFFn; rw [hs_val]; ring
          rw [hf_val, one_mul]
          exact hb.2.1
      linarith
    have h25_lo := hv_lower 1 (100024 / 100) (100025 / 100) 0 h1_mem (by norm_num) (by norm_num) le_rfl
      fun x hx => by
        have hb := bridgeSol_bounds_on_window h1_mem x ⟨by linarith [hx.1], hx.2.le⟩
        have hst1 : Real.smoothTransition (100 * (x - 1000)) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith [hx.1])
        have h1z : bridgeBox1D (100001 / 100) (100002 / 100) (100008 / 100) (100009 / 100) x = 0 :=
          bridgeBox1D_eq_zero_of_ge (by norm_num) (by linarith [hx.1])
        have hb2 := bridgeBox1D_bounds (100009 / 100) (100010 / 100) (100024 / 100) (100025 / 100) x
        have hs_12 : 1 ≤ bridgeSFn 1 x ∧ bridgeSFn 1 x ≤ 2 := by
          unfold bridgeSFn; rw [hst1, h1z]; exact ⟨by linarith [hb2.2], by linarith [hb2.1]⟩
        have hf_nn : 0 ≤ bridgeFFn 1 x := by
          unfold bridgeFFn; nlinarith [hs_12.1, hs_12.2]
        exact mul_nonneg hf_nn (by linarith [hb.2.1])
    linarith

/-- Lipschitz continuous dependence of `(bridgeSol a 1000.25).2` on `a ∈ [0, 1]`. -/
lemma continuousOn_bridgeSol_endpoint :
    ContinuousOn (fun a : ℝ => (bridgeSol a (100025 / 100 : ℝ)).2) (Icc (0 : ℝ) 1) := by
  have hlip : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |(bridgeSol a (100025 / 100 : ℝ)).2 - (bridgeSol b (100025 / 100 : ℝ)).2| ≤
        13600 * |a - b| := by
    intro a ha b hb
    let δ : ℝ := 6800 * |a - b|
    have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
    let D : ℝ → ℝ := fun x =>
      Real.exp (-3 * (x - 1000)) *
        (((bridgeSol a x).1 - (bridgeSol b x).1) ^ 2 +
          ((bridgeSol a x).2 - (bridgeSol b x).2) ^ 2 + δ ^ 2)
    have hDd : ∀ x ∈ Icc (1000 : ℝ) (100025 / 100 : ℝ),
        HasDerivAt D
          (Real.exp (-3 * (x - 1000)) *
            (-3 * (((bridgeSol a x).1 - (bridgeSol b x).1) ^ 2 +
                    ((bridgeSol a x).2 - (bridgeSol b x).2) ^ 2 + δ ^ 2) +
              2 * ((bridgeSol a x).1 - (bridgeSol b x).1) *
                  ((bridgeSol a x).2 - (bridgeSol b x).2) +
              2 * ((bridgeSol a x).2 - (bridgeSol b x).2) *
                  (bridgeFFn a x * (bridgeSol a x).1 - bridgeFFn b x * (bridgeSol b x).1))) x := by
      intro x hx
      have hxoo : x ∈ Ioo (1999 / 2 : ℝ) (2001 / 2 : ℝ) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-3 * (s - 1000)))
          (Real.exp (-3 * (x - 1000)) * (-3)) x := by
        have hl : HasDerivAt (fun s : ℝ => -3 * (s - 1000)) (-3) x := by
          simpa using ((hasDerivAt_id x).sub_const (1000 : ℝ)).const_mul (-3 : ℝ)
        exact hl.exp
      have hd1 : HasDerivAt (fun s : ℝ => (bridgeSol a s).1 - (bridgeSol b s).1)
          ((bridgeSol a x).2 - (bridgeSol b x).2) x :=
        (bridgeSol_fst_hasDerivAt ha hxoo).sub (bridgeSol_fst_hasDerivAt hb hxoo)
      have hd2 : HasDerivAt (fun s : ℝ => (bridgeSol a s).2 - (bridgeSol b s).2)
          (bridgeFFn a x * (bridgeSol a x).1 - bridgeFFn b x * (bridgeSol b x).1) x :=
        (bridgeSol_snd_hasDerivAt ha hxoo).sub (bridgeSol_snd_hasDerivAt hb hxoo)
      have hp1 : HasDerivAt (fun s : ℝ => ((bridgeSol a s).1 - (bridgeSol b s).1) ^ 2)
          (2 * ((bridgeSol a x).1 - (bridgeSol b x).1) *
            ((bridgeSol a x).2 - (bridgeSol b x).2)) x :=
        hasDerivAt_sq hd1
      have hp2 : HasDerivAt (fun s : ℝ => ((bridgeSol a s).2 - (bridgeSol b s).2) ^ 2)
          (2 * ((bridgeSol a x).2 - (bridgeSol b x).2) *
            (bridgeFFn a x * (bridgeSol a x).1 - bridgeFFn b x * (bridgeSol b x).1)) x :=
        hasDerivAt_sq hd2
      have hp12 : HasDerivAt (fun s : ℝ => ((bridgeSol a s).1 - (bridgeSol b s).1) ^ 2 +
          ((bridgeSol a s).2 - (bridgeSol b s).2) ^ 2 + δ ^ 2)
          (2 * ((bridgeSol a x).1 - (bridgeSol b x).1) * ((bridgeSol a x).2 - (bridgeSol b x).2) +
            2 * ((bridgeSol a x).2 - (bridgeSol b x).2) *
              (bridgeFFn a x * (bridgeSol a x).1 - bridgeFFn b x * (bridgeSol b x).1)) x :=
        (hp1.fun_add hp2).add_const (δ ^ 2)
      convert hexp.fun_mul hp12 using 1
      ring
    have hanti : AntitoneOn D (Icc (1000 : ℝ) (100025 / 100 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x hx => (hDd x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hDd x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxc := interior_subset hx
        rw [(hDd x hxc).deriv]
        set Δb : ℝ := (bridgeSol a x).1 - (bridgeSol b x).1
        set Δv : ℝ := (bridgeSol a x).2 - (bridgeSol b x).2
        set E_src : ℝ := (bridgeFFn a x - bridgeFFn b x) * (bridgeSol a x).1
        have hsplit : bridgeFFn a x * (bridgeSol a x).1 - bridgeFFn b x * (bridgeSol b x).1 =
            bridgeFFn b x * Δb + E_src := by
          dsimp only [Δb, E_src]; ring
        rw [hsplit]
        have hf_b := abs_le.mp (bridgeFFn_abs_le_one hb x)
        have hba := bridgeSol_bounds_on_window ha x hxc
        have hE_abs : |E_src| ≤ δ := by
          dsimp only [E_src, δ]
          rw [abs_mul]
          have hba_abs : |(bridgeSol a x).1| ≤ 1360 :=
            abs_le.mpr ⟨by linarith [hba.2.1], hba.2.2⟩
          calc |bridgeFFn a x - bridgeFFn b x| * |(bridgeSol a x).1|
              ≤ (5 * |a - b|) * 1360 :=
                mul_le_mul (bridgeFFn_sub_le a b x ha hb) hba_abs (abs_nonneg _) (by positivity)
            _ = 6800 * |a - b| := by ring
        have hE_sq : E_src ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hE_abs 2
        have hquad : -3 * (Δb ^ 2 + Δv ^ 2 + δ ^ 2) + 2 * Δb * Δv +
            2 * Δv * (bridgeFFn b x * Δb + E_src) =
            -(1 + bridgeFFn b x) * (Δb - Δv) ^ 2 -
              (1 - bridgeFFn b x) * (Δb ^ 2 + Δv ^ 2) -
              (Δv - E_src) ^ 2 + (E_src ^ 2 - 3 * δ ^ 2) - Δb ^ 2 := by
          ring
        rw [hquad]
        have hneg : -(1 + bridgeFFn b x) * (Δb - Δv) ^ 2 -
            (1 - bridgeFFn b x) * (Δb ^ 2 + Δv ^ 2) -
            (Δv - E_src) ^ 2 + (E_src ^ 2 - 3 * δ ^ 2) - Δb ^ 2 ≤ 0 := by
          nlinarith [hf_b.1, hf_b.2, hE_sq, sq_nonneg (Δb - Δv), sq_nonneg Δb,
            sq_nonneg Δv, sq_nonneg (Δv - E_src), sq_nonneg δ]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg
    have hD_end : D (100025 / 100 : ℝ) ≤ D 1000 :=
      hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hD0 : D 1000 = δ ^ 2 := by
      dsimp only [D]
      rw [bridgeSol_init ha, bridgeSol_init hb]
      norm_num
    have hexp_lo : (1 / 4 : ℝ) ≤ Real.exp (-3 * ((100025 / 100 : ℝ) - 1000)) := by
      have h1 := Real.add_one_le_exp (-3 * ((100025 / 100 : ℝ) - 1000))
      linarith
    have hdv_sq : |(bridgeSol a (100025 / 100 : ℝ)).2 -
        (bridgeSol b (100025 / 100 : ℝ)).2| ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [sq_abs]
      have hnn : 0 ≤ ((bridgeSol a (100025 / 100 : ℝ)).1 - (bridgeSol b (100025 / 100 : ℝ)).1) ^ 2 +
          ((bridgeSol a (100025 / 100 : ℝ)).2 - (bridgeSol b (100025 / 100 : ℝ)).2) ^ 2 + δ ^ 2 := by
        positivity
      have hmul : (1 / 4 : ℝ) *
          (((bridgeSol a (100025 / 100 : ℝ)).1 - (bridgeSol b (100025 / 100 : ℝ)).1) ^ 2 +
            ((bridgeSol a (100025 / 100 : ℝ)).2 - (bridgeSol b (100025 / 100 : ℝ)).2) ^ 2 + δ ^ 2) ≤
          D (100025 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hexp_lo hnn
      nlinarith [sq_nonneg ((bridgeSol a (100025 / 100 : ℝ)).1 -
        (bridgeSol b (100025 / 100 : ℝ)).1)]
    have h2δ : |(bridgeSol a (100025 / 100 : ℝ)).2 -
        (bridgeSol b (100025 / 100 : ℝ)).2| ≤ 2 * δ := by
      nlinarith [abs_nonneg ((bridgeSol a (100025 / 100 : ℝ)).2 -
        (bridgeSol b (100025 / 100 : ℝ)).2)]
    dsimp only [δ] at h2δ
    linarith
  rw [Metric.continuousOn_iff]
  intro a ha ε hε
  refine ⟨ε / 13601, by positivity, fun b hb hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |(bridgeSol b (100025 / 100 : ℝ)).2 - (bridgeSol a (100025 / 100 : ℝ)).2|
      ≤ 13600 * |b - a| := hlip b hb a ha
    _ < 13601 * (ε / 13601) := by nlinarith [abs_nonneg (b - a)]
    _ = ε := by field_simp

/-- Existence of the shooting parameter `a_star ∈ [0, 1]` achieving `(bridgeSol a_star 1000.25).2 = -1`. -/
lemma exists_bridge_shooting_param :
    ∃ a_star ∈ Icc (0 : ℝ) 1, (bridgeSol a_star (100025 / 100 : ℝ)).2 = -1 := by
  have hsigns := bridgeSol_endpoint_signs
  have hmem : (-1 : ℝ) ∈ Icc ((bridgeSol 0 (100025 / 100 : ℝ)).2)
      ((bridgeSol 1 (100025 / 100 : ℝ)).2) :=
    ⟨by linarith [hsigns.1], by linarith [hsigns.2]⟩
  exact intermediate_value_Icc zero_le_one continuousOn_bridgeSol_endpoint hmem

def bridgeAStar : ℝ :=
  exists_bridge_shooting_param.choose

lemma bridgeAStar_mem : bridgeAStar ∈ Icc (0 : ℝ) 1 :=
  exists_bridge_shooting_param.choose_spec.1

lemma bridgeSol_aStar_vel_end :
    (bridgeSol bridgeAStar (100025 / 100 : ℝ)).2 = -1 :=
  exists_bridge_shooting_param.choose_spec.2

/-- Total meridian arc length `w_star = 1000.25 + B(1000.25) ∈ [1640.25, 2360.25]`. -/
def bridgeWStar : ℝ :=
  (100025 / 100 : ℝ) + (bridgeSol bridgeAStar (100025 / 100 : ℝ)).1

lemma bridgeWStar_bounds :
    (164025 / 100 : ℝ) ≤ bridgeWStar ∧ bridgeWStar ≤ (236025 / 100 : ℝ) := by
  have hb := bridgeSol_bounds_on_window bridgeAStar_mem (100025 / 100 : ℝ) ⟨by norm_num, le_rfl⟩
  unfold bridgeWStar
  exact ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩

/-- Uniqueness on `[999.6, 1000]`: `bridgeSol bridgeAStar w = (w, 1)`. -/
lemma bridgeSol_aStar_eq_left {w : ℝ} (hw : w ∈ Icc (9996 / 10 : ℝ) 1000) :
    bridgeSol bridgeAStar w = (w, 1) := by
  have hv_zero : ∀ t ∈ Icc (9996 / 10 : ℝ) 1000,
      HasDerivAt (fun x => (bridgeSol bridgeAStar x).2) 0 t := by
    intro t ht
    have hd := bridgeSol_snd_hasDerivAt bridgeAStar_mem (w := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [bridgeFFn_eq_zero_of_le bridgeAStar ht.2, zero_mul] at hd
    exact hd
  have hv_eq : ∀ t ∈ Icc (9996 / 10 : ℝ) 1000, (bridgeSol bridgeAStar t).2 = 1 := by
    intro t ht
    have h := (eq_endpoints_of_hasDerivAt_zero (by norm_num) hv_zero ht).2
    rw [bridgeSol_init bridgeAStar_mem] at h
    exact h
  have hu_zero : ∀ t ∈ Icc (9996 / 10 : ℝ) 1000,
      HasDerivAt (fun x => (bridgeSol bridgeAStar x).1 - x) 0 t := by
    intro t ht
    have hd := (bridgeSol_fst_hasDerivAt bridgeAStar_mem (w := t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub (hasDerivAt_id t)
    rw [hv_eq t ht, sub_self] at hd
    exact hd
  have hu_w := (eq_endpoints_of_hasDerivAt_zero (by norm_num) hu_zero hw).2
  rw [bridgeSol_init bridgeAStar_mem] at hu_w
  ext
  · linarith
  · exact hv_eq w hw

/-- Uniqueness on `[1000.25, 1000.4]`: `bridgeSol bridgeAStar w = (bridgeWStar - w, -1)`. -/
lemma bridgeSol_aStar_eq_right {w : ℝ}
    (hw : w ∈ Icc (100025 / 100 : ℝ) (10004 / 10 : ℝ)) :
    bridgeSol bridgeAStar w = (bridgeWStar - w, -1) := by
  have hv_zero : ∀ t ∈ Icc (100025 / 100 : ℝ) (10004 / 10 : ℝ),
      HasDerivAt (fun x => (bridgeSol bridgeAStar x).2) 0 t := by
    intro t ht
    have hd := bridgeSol_snd_hasDerivAt bridgeAStar_mem (w := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [bridgeFFn_eq_zero_of_ge bridgeAStar ht.1, zero_mul] at hd
    exact hd
  have hv_eq : ∀ t ∈ Icc (100025 / 100 : ℝ) (10004 / 10 : ℝ),
      (bridgeSol bridgeAStar t).2 = -1 := by
    intro t ht
    have h := (eq_endpoints_of_hasDerivAt_zero (by norm_num) hv_zero ht).1
    rw [bridgeSol_aStar_vel_end] at h
    exact h
  have hu_zero : ∀ t ∈ Icc (100025 / 100 : ℝ) (10004 / 10 : ℝ),
      HasDerivAt (fun x => (bridgeSol bridgeAStar x).1 - (bridgeWStar - x)) 0 t := by
    intro t ht
    have hlin : HasDerivAt (fun x : ℝ => bridgeWStar - x) (-1) t :=
      ((hasDerivAt_const t bridgeWStar).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd := (bridgeSol_fst_hasDerivAt bridgeAStar_mem (w := t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub hlin
    rw [hv_eq t ht, sub_self] at hd
    exact hd
  have hu_w := (eq_endpoints_of_hasDerivAt_zero (by norm_num) hu_zero hw).1
  have hu_0 : (bridgeSol bridgeAStar (100025 / 100 : ℝ)).1 -
      (bridgeWStar - (100025 / 100 : ℝ)) = 0 := by
    unfold bridgeWStar; ring
  rw [hu_0] at hu_w
  ext
  · linarith
  · exact hv_eq w hw

/-- Global `C^∞` warped-sphere radius `B_bridge : ℝ → ℝ` agreeing with `w` on `(-∞, 1000]`,
`(bridgeSol bridgeAStar w).1` on `[999.6, 1000.4]`, and `bridgeWStar - w` on `[1000.25, ∞)`. -/
def bridgeB (w : ℝ) : ℝ :=
  if w ≤ 9998 / 10 then w
  else if w < 10003 / 10 then (bridgeSol bridgeAStar w).1
  else bridgeWStar - w

/-- Global `C^∞` extrinsic-curvature profile `s_bridge : ℝ → ℝ` (`0` on `(-∞, 1000]`,
`2` on `[1000.25, ∞)`). -/
def bridgeS (w : ℝ) : ℝ :=
  bridgeSFn bridgeAStar w

lemma contDiff_bridgeS : ContDiff ℝ ∞ bridgeS :=
  contDiff_bridgeSFn bridgeAStar

lemma bridgeB_eq_left {w : ℝ} (hw : w ≤ 1000) : bridgeB w = w := by
  unfold bridgeB
  split_ifs with h1 h2
  · rfl
  · push Not at h1
    exact congrArg Prod.fst (bridgeSol_aStar_eq_left ⟨by linarith, hw⟩)
  · linarith

lemma bridgeB_eq_mid {w : ℝ} (hw : w ∈ Ioo (9996 / 10 : ℝ) (10004 / 10 : ℝ)) :
    bridgeB w = (bridgeSol bridgeAStar w).1 := by
  unfold bridgeB
  split_ifs with h1 h2
  · exact (congrArg Prod.fst (bridgeSol_aStar_eq_left ⟨hw.1.le, by linarith⟩)).symm
  · rfl
  · push Not at h2
    exact (congrArg Prod.fst (bridgeSol_aStar_eq_right ⟨by linarith, hw.2.le⟩)).symm

lemma bridgeB_eq_right {w : ℝ} (hw : (100025 / 100 : ℝ) ≤ w) :
    bridgeB w = bridgeWStar - w := by
  unfold bridgeB
  split_ifs with h1 h2
  · linarith
  · exact congrArg Prod.fst (bridgeSol_aStar_eq_right ⟨hw, by linarith⟩)
  · rfl

lemma contDiff_bridgeB : ContDiff ℝ ∞ bridgeB := by
  rw [contDiff_iff_contDiffAt]
  intro w
  rcases lt_or_ge w 1000 with hw1 | hw1
  · refine contDiff_id.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hw1] with x hx
    exact bridgeB_eq_left (le_of_lt hx)
  · rcases lt_or_ge w (10003 / 10 : ℝ) with hw2 | hw2
    · have hmem : w ∈ Ioo (9996 / 10 : ℝ) (10004 / 10 : ℝ) := ⟨by linarith, by linarith⟩
      have hcd : ContDiffAt ℝ ∞ (fun x => (bridgeSol bridgeAStar x).1) w :=
        contDiff_fst.contDiffAt.comp w
          ((bridgeSol_contDiffOn bridgeAStar_mem).contDiffAt
            (Ioo_mem_nhds (by linarith : (1999 / 2 : ℝ) < w) (by linarith : w < (2001 / 2 : ℝ))))
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
      exact bridgeB_eq_mid hx
    · have hgt : (100025 / 100 : ℝ) < w := by linarith
      refine ((contDiff_const (c := bridgeWStar)).sub contDiff_id).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact bridgeB_eq_right (le_of_lt hx)

lemma bridgeB_pos {w : ℝ} (hw0 : 0 < w) (hw1 : w < bridgeWStar) :
    0 < bridgeB w := by
  rcases le_or_gt w 1000 with hle | hgt
  · rw [bridgeB_eq_left hle]; exact hw0
  · rcases lt_or_ge w (100025 / 100 : ℝ) with hmid | hge
    · rw [bridgeB_eq_mid ⟨by linarith, by linarith⟩]
      have hb := bridgeSol_bounds_on_window bridgeAStar_mem w ⟨hgt.le, hmid.le⟩
      linarith [hb.2.1]
    · rw [bridgeB_eq_right hge]
      linarith

/-- Global 1D warped-product Hamiltonian ODE identity on `ℝ`:
`B_bridge''(w) = s_bridge(w) * (2 - s_bridge(w)) * B_bridge(w)`. -/
lemma deriv_deriv_bridgeB (w : ℝ) :
    deriv (deriv bridgeB) w = bridgeS w * (2 - bridgeS w) * bridgeB w := by
  rcases lt_or_ge w 1000 with hw1 | hw1
  · have hev_d : deriv bridgeB =ᶠ[𝓝 w] (fun _ => (1 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hw1] with x hx
      have hx_ev : bridgeB =ᶠ[𝓝 x] id := by
        filter_upwards [Iio_mem_nhds hx] with z hz
        exact bridgeB_eq_left (le_of_lt hz)
      rw [hx_ev.deriv_eq, deriv_id]
    rw [hev_d.deriv_eq, deriv_const, bridgeS, bridgeSFn_eq_zero_of_le _ hw1.le]
    ring
  · rcases lt_or_ge w (10003 / 10 : ℝ) with hw2 | hw2
    · have hmem : w ∈ Ioo (9996 / 10 : ℝ) (10004 / 10 : ℝ) := ⟨by linarith, by linarith⟩
      have hev_d : deriv bridgeB =ᶠ[𝓝 w] (fun x => (bridgeSol bridgeAStar x).2) := by
        filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
        have hx_ev : bridgeB =ᶠ[𝓝 x] (fun z => (bridgeSol bridgeAStar z).1) := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
          exact bridgeB_eq_mid hz
        rw [hx_ev.deriv_eq,
          (bridgeSol_fst_hasDerivAt bridgeAStar_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩).deriv]
      rw [hev_d.deriv_eq,
        (bridgeSol_snd_hasDerivAt bridgeAStar_mem ⟨by linarith, by linarith⟩).deriv,
        ← bridgeB_eq_mid hmem]
      rfl
    · have hgt : (100025 / 100 : ℝ) < w := by linarith
      have hev_d : deriv bridgeB =ᶠ[𝓝 w] (fun _ => (-1 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        have hx_ev : bridgeB =ᶠ[𝓝 x] (fun z => bridgeWStar - z) := by
          filter_upwards [Ioi_mem_nhds hx] with z hz
          exact bridgeB_eq_right (le_of_lt hz)
        have hd_lin : HasDerivAt (fun z : ℝ => bridgeWStar - z) (-1) x :=
          ((hasDerivAt_const x bridgeWStar).sub (hasDerivAt_id x)).congr_deriv (by ring)
        rw [hx_ev.deriv_eq, hd_lin.deriv]
      rw [hev_d.deriv_eq, deriv_const, bridgeS, bridgeSFn_eq_two_of_ge _ hgt.le]
      ring

end TruthMines.Results.CompactPastVacuumCauchyHorizon
