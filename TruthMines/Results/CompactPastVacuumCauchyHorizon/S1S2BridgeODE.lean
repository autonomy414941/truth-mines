module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.ODEInterface
import TruthMines.Results.CompactPastVacuumCauchyHorizon.ExteriorPolynomialODE
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds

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

/-! ### 2. The two open solid tori and their smooth gluing -/

namespace BridgeGeometry

private abbrev c3 (i : Fin 3) : Vec3→L[ℝ] ℝ := EuclideanSpace.proj i

private def bridgeX (u : Vec3) : ℝ := torusRho3 u - 5000
private def bridgeY (u : Vec3) : ℝ := u 2
private def bridgeRSq (u : Vec3) : ℝ := (bridgeX u)^2 + (bridgeY u)^2
private def bridgeR (u : Vec3) : ℝ := Real.sqrt (bridgeRSq u)
private def bridgePStar : Vec3 := mkVec3 5000 0 0
private def bridgeOmega1Set : Set Vec3 := {u | bridgeR u < bridgeWStar - 10}
private def bridgeOmega2Set : Set Vec3 := {u | bridgeR u < 20 ∧ u ≠ bridgePStar}

private theorem rhoSq_nonneg (u : Vec3) : 0≤torusRhoSq3 u := by unfold torusRhoSq3; positivity
private theorem rho_nonneg (u : Vec3) : 0≤torusRho3 u := Real.sqrt_nonneg _
private theorem rho_sq (u : Vec3) : (torusRho3 u)^2=torusRhoSq3 u :=
  Real.sq_sqrt (rhoSq_nonneg u)
private theorem bridgeR_nonneg (u : Vec3) : 0≤bridgeR u := Real.sqrt_nonneg _
private theorem bridgeR_sq (u : Vec3) : (bridgeR u)^2=bridgeRSq u :=
  Real.sq_sqrt (by unfold bridgeRSq; positivity)

private theorem minorX_le_radius (u : Vec3) : |bridgeX u|≤bridgeR u := by
  have H := bridgeR_sq u
  unfold bridgeRSq at H
  nlinarith [bridgeR_nonneg u, sq_abs (bridgeX u),abs_nonneg (bridgeX u),sq_nonneg (bridgeY u)]

private theorem minorY_le_radius (u : Vec3) : |bridgeY u|≤bridgeR u := by
  have H := bridgeR_sq u
  unfold bridgeRSq at H
  nlinarith [bridgeR_nonneg u,sq_abs (bridgeY u),abs_nonneg (bridgeY u),sq_nonneg (bridgeX u)]

private theorem rho_pos_of_tube {u : Vec3} (hu : bridgeR u<5000) : 0<torusRho3 u := by
  have H := (neg_abs_le (bridgeX u)).trans' (neg_le_neg (minorX_le_radius u))
  unfold bridgeX at H
  linarith

private theorem rhoSq_pos_of_tube {u : Vec3} (hu : bridgeR u<5000) : 0<torusRhoSq3 u := by
  rw [←rho_sq]
  exact sq_pos_of_pos (rho_pos_of_tube hu)

private theorem wStar_range : 1600<bridgeWStar ∧ bridgeWStar<2400 := by
  constructor <;> linarith [bridgeWStar_bounds.1,bridgeWStar_bounds.2]

private theorem rho_continuous : Continuous torusRho3 :=
  Real.continuous_sqrt.comp (((c3 0).continuous.pow 2).add ((c3 1).continuous.pow 2))
private theorem bridgeX_continuous : Continuous bridgeX := rho_continuous.sub continuous_const
private theorem bridgeY_continuous : Continuous bridgeY := (c3 2).continuous
private theorem bridgeRSq_continuous : Continuous bridgeRSq :=
  (bridgeX_continuous.pow 2).add (bridgeY_continuous.pow 2)
private theorem bridgeR_continuous : Continuous bridgeR :=
  Real.continuous_sqrt.comp bridgeRSq_continuous

private theorem bridgeOmega1_open : IsOpen bridgeOmega1Set :=
  isOpen_lt bridgeR_continuous continuous_const
private theorem bridgeOmega2_open : IsOpen bridgeOmega2Set :=
  (isOpen_lt bridgeR_continuous continuous_const).inter isOpen_compl_singleton

private theorem rho_smoothAt {u : Vec3} (hu : 0<torusRhoSq3 u) :
    ContDiffAt ℝ ∞ torusRho3 u :=
  contDiffAt_sqrt_of_pos (((c3 0).contDiff.contDiffAt.pow 2).add ((c3 1).contDiff.contDiffAt.pow 2)) hu
private theorem bridgeX_smoothAt {u : Vec3} (hu : 0<torusRhoSq3 u) :
    ContDiffAt ℝ ∞ bridgeX u := (rho_smoothAt hu).sub contDiffAt_const
private theorem bridgeRSq_smoothAt {u : Vec3} (hu : 0<torusRhoSq3 u) :
    ContDiffAt ℝ ∞ bridgeRSq u :=
  ((bridgeX_smoothAt hu).pow 2).add ((c3 2).contDiff.contDiffAt.pow 2)
private theorem bridgeR_smoothAt {u : Vec3} (hu : 0<torusRhoSq3 u) (hr : 0<bridgeR u) :
    ContDiffAt ℝ ∞ bridgeR u := contDiffAt_sqrt_of_pos (bridgeRSq_smoothAt hu) (by
  rw [←bridgeR_sq]; exact sq_pos_of_pos hr)

private def tubeParam (θ x y : ℝ) : Vec3 :=
  mkVec3 ((5000+x)*Real.cos θ) ((5000+x)*Real.sin θ) y

private theorem tubeParam_rho {θ x y : ℝ} (hx : 0<5000+x) :
    torusRho3 (tubeParam θ x y)=5000+x := by
  unfold torusRho3 torusRhoSq3 tubeParam
  simp only [mkVec3_zero,mkVec3_one]
  have H : ((5000+x)*Real.cos θ)^2+((5000+x)*Real.sin θ)^2=(5000+x)^2 := by
    calc
      _=(5000+x)^2*(Real.cos θ^2+Real.sin θ^2) := by ring
      _=_ := by rw [Real.cos_sq_add_sin_sq,mul_one]
  rw [H,Real.sqrt_sq hx.le]

private theorem tubeParam_radius {θ x y : ℝ} (hx : 0<5000+x) :
    bridgeR (tubeParam θ x y)=Real.sqrt (x^2+y^2) := by
  unfold bridgeR bridgeRSq bridgeX bridgeY
  rw [tubeParam_rho hx]
  simp [tubeParam]

private theorem tubeParam_rep {u : Vec3} (_hu : 0<torusRho3 u) :
    tubeParam (Complex.arg ⟨u 0,u 1⟩) (bridgeX u) (bridgeY u)=u := by
  let z : ℂ := ⟨u 0,u 1⟩
  have hz : ‖z‖=torusRho3 u := by
    rw [Complex.norm_def,Complex.normSq_mk]
    unfold torusRho3 torusRhoSq3
    congr 1
    ring
  have h : 5000+bridgeX u=‖z‖ := by unfold bridgeX; rw [hz]; ring
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [tubeParam,h,z,Complex.norm_mul_cos_arg]
  · simp [tubeParam,h,z,Complex.norm_mul_sin_arg]
  · simp [tubeParam,bridgeY]

private theorem tubeParam_smooth :
    ContDiff ℝ ∞ (fun q : ℝ × ℂ=>tubeParam q.1 q.2.re q.2.im) := by
  unfold tubeParam
  have hre := Complex.reCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℂ→ℂ))
  have him := Complex.imCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℂ→ℂ))
  apply contDiff_mkVec3
  · exact (contDiff_const.add hre).mul (Real.contDiff_cos.comp contDiff_fst)
  · exact (contDiff_const.add hre).mul (Real.contDiff_sin.comp contDiff_fst)
  · exact him

private theorem solidTube_connected {a : ℝ} (ha : 0<a) (ha' : a<5000) :
    IsConnected {u : Vec3 | bridgeR u<a} := by
  let D : Set (ℝ × ℂ) := Set.univ ×ˢ Metric.ball 0 a
  let F : ℝ × ℂ→Vec3 := fun q=>tubeParam q.1 q.2.re q.2.im
  have hD : IsConnected D := isConnected_univ.prod (Metric.isConnected_ball ha)
  have hF : Continuous F := tubeParam_smooth.continuous
  have hEq : F '' D={u | bridgeR u<a} := by
    ext u
    constructor
    · rintro ⟨⟨θ,z⟩,⟨_,hz⟩,rfl⟩
      have hz' : ‖z‖<a := by simpa [Metric.mem_ball,dist_zero_right] using hz
      have hzz : z.re^2+z.im^2=‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
      have hpos : 0<5000+z.re := by linarith [Complex.abs_re_le_norm z,neg_abs_le z.re]
      change bridgeR (tubeParam θ z.re z.im)<a
      rw [tubeParam_radius hpos,hzz,Real.sqrt_sq (norm_nonneg _)]
      exact hz'
    · intro hu
      let z : ℂ := ⟨bridgeX u,bridgeY u⟩
      have hz : ‖z‖=bridgeR u := by
        rw [Complex.norm_def,Complex.normSq_mk]
        unfold bridgeR bridgeRSq
        congr 1
        ring
      refine ⟨(Complex.arg ⟨u 0,u 1⟩,z),⟨mem_univ _,?_⟩,?_⟩
      · simpa [Metric.mem_ball,dist_zero_right,hz] using hu
      · exact tubeParam_rep (rho_pos_of_tube (hu.trans ha'))
  rw [←hEq]
  exact hD.image F hF.continuousOn

private theorem puncture_radius : bridgeR bridgePStar=0 := by
  have H : bridgePStar=tubeParam 0 0 0 := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [bridgePStar,tubeParam]
  rw [H,tubeParam_radius (by norm_num)]
  norm_num

private theorem annularTube_connected {a : ℝ} (ha : 0<a) (ha' : a<5000) :
    IsConnected {u : Vec3 | 0<bridgeR u ∧ bridgeR u<a} := by
  let D : Set (ℝ × ℝ × ℝ) := Set.univ ×ˢ Set.univ ×ˢ Ioo 0 a
  let F : ℝ × ℝ × ℝ→Vec3 := fun q=>tubeParam q.1 (q.2.2*Real.cos q.2.1) (q.2.2*Real.sin q.2.1)
  have hD : IsConnected D := isConnected_univ.prod (isConnected_univ.prod (isConnected_Ioo ha))
  have hF : Continuous F := by
    unfold F tubeParam mkVec3
    fun_prop
  have hEq : F '' D={u | 0<bridgeR u ∧ bridgeR u<a} := by
    ext u
    constructor
    · rintro ⟨⟨θ,φ,r⟩,⟨_,_,hr⟩,rfl⟩
      have hsq : (r*Real.cos φ)^2+(r*Real.sin φ)^2=r^2 := by
        calc
          _=r^2*(Real.cos φ^2+Real.sin φ^2) := by ring
          _=_ := by rw [Real.cos_sq_add_sin_sq,mul_one]
      have hx : 0<5000+r*Real.cos φ := by
        nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) hr.1.le,ha',hr.2]
      change 0<bridgeR (tubeParam θ _ _) ∧ bridgeR (tubeParam θ _ _)<a
      rw [tubeParam_radius hx,hsq,Real.sqrt_sq hr.1.le]
      exact hr
    · rintro ⟨hu0,hua⟩
      let z : ℂ := ⟨bridgeX u,bridgeY u⟩
      have hz : ‖z‖=bridgeR u := by
        rw [Complex.norm_def,Complex.normSq_mk]
        unfold bridgeR bridgeRSq
        congr 1
        ring
      have hx : bridgeR u*Real.cos (Complex.arg z)=bridgeX u := by rw [←hz,Complex.norm_mul_cos_arg]
      have hy : bridgeR u*Real.sin (Complex.arg z)=bridgeY u := by rw [←hz,Complex.norm_mul_sin_arg]
      refine ⟨(Complex.arg ⟨u 0,u 1⟩,Complex.arg z,bridgeR u),⟨mem_univ _,mem_univ _,hu0,hua⟩,?_⟩
      change tubeParam _ _ _=u
      rw [hx,hy]
      exact tubeParam_rep (rho_pos_of_tube (hua.trans ha'))
  rw [←hEq]
  exact hD.image F hF.continuousOn

private theorem omega2_connected : IsConnected bridgeOmega2Set := by
  let A : Set Vec3 := {u | 0<bridgeR u ∧ bridgeR u<20}
  have hA : IsConnected A := annularTube_connected (by norm_num) (by norm_num)
  have hSub : A⊆bridgeOmega2Set := by
    rintro u ⟨hu0,hu⟩
    refine ⟨hu,?_⟩
    intro h; rw [h,puncture_radius] at hu0; exact (lt_irrefl _ hu0)
  have hClos : bridgeOmega2Set⊆closure A := by
    intro u hu
    by_cases hr : 0<bridgeR u
    · exact subset_closure ⟨hr,hu.1⟩
    · have hr0 : bridgeR u=0 := le_antisymm (le_of_not_gt hr) (bridgeR_nonneg u)
      have hXY : bridgeX u=0 ∧ bridgeY u=0 := by
        have H:=bridgeR_sq u
        rw [hr0] at H
        unfold bridgeRSq at H
        constructor <;> nlinarith [sq_nonneg (bridgeX u),sq_nonneg (bridgeY u)]
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t:=min (ε/2) 1
      have ht : 0<t := lt_min (by linarith) zero_lt_one
      have htε : t<ε := (min_le_left _ _).trans_lt (by linarith)
      have ht20 : t<20 := (min_le_right _ _).trans_lt (by norm_num)
      let v:=mkVec3 (u 0) (u 1) t
      have hx : bridgeX v=0 := by
        unfold bridgeX torusRho3 torusRhoSq3 v
        simp only [mkVec3_zero,mkVec3_one]
        exact hXY.1
      have hy : bridgeY v=t := by simp [bridgeY,v]
      have hrv : bridgeR v=t := by
        unfold bridgeR bridgeRSq
        rw [hx,hy]
        simp [Real.sqrt_sq ht.le]
      refine ⟨v,⟨by rwa [hrv],by rwa [hrv]⟩,?_⟩
      have hdist : dist u v=t := by
        rw [dist_eq_norm]
        have H:=vec3_norm_sq (u-v)
        simp only [PiLp.sub_apply,v,mkVec3_zero,mkVec3_one,mkVec3_two,sub_self] at H
        have hu2 : u 2=0 := hXY.2
        rw [hu2,zero_sub,neg_sq] at H
        nlinarith [norm_nonneg (u-v)]
      rw [hdist]
      exact htε
  exact ⟨hA.nonempty.mono hSub,hA.isPreconnected.subset_closure hSub hClos⟩

private theorem omega1_connected : IsConnected bridgeOmega1Set :=
  solidTube_connected (by linarith [wStar_range.1]) (by linarith [wStar_range.2])

private def tubeMove (u : Vec3) (x y : ℝ) : Vec3 :=
  let lam:=(5000+x)/torusRho3 u
  mkVec3 (lam*u 0) (lam*u 1) y

private theorem tubeMove_rho {u : Vec3} {x y : ℝ} (hu : 0<torusRho3 u) (hx : 0<5000+x) :
    torusRho3 (tubeMove u x y)=5000+x := by
  change Real.sqrt (torusRhoSq3 (tubeMove u x y))=5000+x
  have hρ : (torusRho3 u)^2=u 0^2+u 1^2 := rho_sq u
  have H : torusRhoSq3 (mkVec3 (((5000+x)/torusRho3 u)*u 0) (((5000+x)/torusRho3 u)*u 1) y)=(5000+x)^2 := by
    unfold torusRhoSq3
    simp only [mkVec3_zero,mkVec3_one]
    field_simp [hu.ne']
    nlinarith [hρ]
  change Real.sqrt (torusRhoSq3 (mkVec3 (((5000+x)/torusRho3 u)*u 0) (((5000+x)/torusRho3 u)*u 1) y))=5000+x
  rw [H,Real.sqrt_sq hx.le]

private theorem tubeMove_x {u : Vec3} {x y : ℝ} (hu : 0<torusRho3 u) (hx : 0<5000+x) :
    bridgeX (tubeMove u x y)=x := by unfold bridgeX; rw [tubeMove_rho hu hx]; ring
private theorem tubeMove_y (u : Vec3) (x y : ℝ) : bridgeY (tubeMove u x y)=y := by
  simp [bridgeY,tubeMove]

private theorem tubeMove_circle {u : Vec3} {x y : ℝ} (hu : 0<torusRho3 u) (hx : 0<5000+x) :
    torusCircleProj3 (tubeMove u x y)=torusCircleProj3 u := by
  have hρ := tubeMove_rho (y:=y) hu hx
  have h₁ : 0<torusRhoSq3 u := by rw [←rho_sq]; exact sq_pos_of_pos hu
  have h₂ : 0<torusRhoSq3 (tubeMove u x y) := by rw [←rho_sq,hρ]; exact sq_pos_of_pos hx
  ext
  unfold torusCircleProj3
  simp only [dite_eq_left h₁,dite_eq_left h₂]
  apply Complex.ext
  · change (tubeMove u x y) 0/torusRho3 (tubeMove u x y)=u 0/torusRho3 u
    rw [hρ]
    simp only [tubeMove,mkVec3_zero]
    field_simp [hu.ne',hx.ne']
  · change (tubeMove u x y) 1/torusRho3 (tubeMove u x y)=u 1/torusRho3 u
    rw [hρ]
    simp only [tubeMove,mkVec3_one]
    field_simp [hu.ne',hx.ne']

private theorem tubeMove_agree {u : Vec3} (hu : 0<torusRho3 u) :
    tubeMove u (bridgeX u) (bridgeY u)=u := by
  have h : (5000+bridgeX u)/torusRho3 u=1 := by unfold bridgeX; field_simp [hu.ne']; ring
  apply PiLp.ext; intro i; fin_cases i <;> simp [tubeMove,h,bridgeY]

private theorem tubeMove_zero (u : Vec3) (x y : ℝ) :
    tubeMove u x y 0=(5000+x)/torusRho3 u*u 0 := by simp [tubeMove]
private theorem tubeMove_one (u : Vec3) (x y : ℝ) :
    tubeMove u x y 1=(5000+x)/torusRho3 u*u 1 := by simp [tubeMove]

private theorem tubeMove_comp {u : Vec3} {x y x' y' : ℝ}
    (hu : 0<torusRho3 u) (hx : 0<5000+x) :
    tubeMove (tubeMove u x y) x' y'=tubeMove u x' y' := by
  have hρ := tubeMove_rho (y:=y) hu hx
  apply PiLp.ext; intro i; fin_cases i
  · change tubeMove (tubeMove u x y) x' y' 0=tubeMove u x' y' 0
    simp only [tubeMove_zero]
    rw [hρ]
    field_simp [hu.ne',hx.ne']
  · change tubeMove (tubeMove u x y) x' y' 1=tubeMove u x' y' 1
    simp only [tubeMove_one]
    rw [hρ]
    field_simp [hu.ne',hx.ne']
  · simp [tubeMove]

private def rawGlueFwd (u : Vec3) : Vec3 :=
  let a:=(bridgeWStar-bridgeR u)/bridgeR u
  tubeMove u (a*bridgeX u) (a*bridgeY u)

private theorem rawGlue_coordinates {u : Vec3} (hu0 : 0<bridgeR u) (huW : bridgeR u<bridgeWStar) :
    let a:=(bridgeWStar-bridgeR u)/bridgeR u
    bridgeX (rawGlueFwd u)=a*bridgeX u ∧ bridgeY (rawGlueFwd u)=a*bridgeY u ∧
    bridgeR (rawGlueFwd u)=bridgeWStar-bridgeR u ∧
    torusCircleProj3 (rawGlueFwd u)=torusCircleProj3 u := by
  let r:=bridgeR u
  let a:=(bridgeWStar-r)/r
  have hr : 0<r := hu0
  have hrW : 0<bridgeWStar-r := sub_pos.mpr huW
  have ha : 0<a := div_pos hrW hr
  have haR : a*r=bridgeWStar-r := by dsimp [a]; field_simp
  have hu : 0<torusRho3 u := rho_pos_of_tube (huW.trans (wStar_range.2.trans (by norm_num)))
  have hx : 0<5000+a*bridgeX u := by
    have h := mul_le_mul_of_nonneg_left ((neg_abs_le (bridgeX u)).trans' (neg_le_neg (minorX_le_radius u))) ha.le
    change a*(-r)≤a*bridgeX u at h
    rw [mul_neg,haR] at h
    linarith [wStar_range.2]
  have hX : bridgeX (rawGlueFwd u)=a*bridgeX u := tubeMove_x hu hx
  have hY : bridgeY (rawGlueFwd u)=a*bridgeY u := tubeMove_y _ _ _
  have hR : bridgeR (rawGlueFwd u)=bridgeWStar-r := by
    have H:=bridgeR_sq (rawGlueFwd u)
    unfold bridgeRSq at H
    rw [hX,hY] at H
    have H' : (a*bridgeX u)^2+(a*bridgeY u)^2=(a*r)^2 := by
      calc
        _=a^2*(bridgeX u^2+bridgeY u^2) := by ring
        _=a^2*r^2 := by rw [bridgeR_sq]; rfl
        _=_ := by ring
    rw [H',haR] at H
    nlinarith [bridgeR_nonneg (rawGlueFwd u)]
  exact ⟨hX,hY,hR,tubeMove_circle hu hx⟩

private theorem rawGlue_involutive {u : Vec3} (hu0 : 0<bridgeR u) (huW : bridgeR u<bridgeWStar) :
    rawGlueFwd (rawGlueFwd u)=u := by
  let r:=bridgeR u
  let a:=(bridgeWStar-r)/r
  obtain ⟨hX,hY,hR,_⟩ := rawGlue_coordinates hu0 huW
  have hu : 0<torusRho3 u := rho_pos_of_tube (huW.trans (wStar_range.2.trans (by norm_num)))
  have ha : 0<a := div_pos (sub_pos.mpr huW) hu0
  have hx : 0<5000+a*bridgeX u := by
    have h := mul_le_mul_of_nonneg_left ((neg_abs_le (bridgeX u)).trans' (neg_le_neg (minorX_le_radius u))) ha.le
    change a*(-r)≤a*bridgeX u at h
    have H : a*r=bridgeWStar-r := by
      have hrne : r≠0 := hu0.ne'
      change (bridgeWStar-r)/r*r=bridgeWStar-r
      exact div_mul_cancel₀ _ hrne
    rw [mul_neg,H] at h
    linarith [wStar_range.2]
  change tubeMove (tubeMove u (a*bridgeX u) (a*bridgeY u))
    (((bridgeWStar-bridgeR (tubeMove u (a*bridgeX u) (a*bridgeY u)))/bridgeR (tubeMove u (a*bridgeX u) (a*bridgeY u)))*bridgeX (tubeMove u (a*bridgeX u) (a*bridgeY u)))
    (((bridgeWStar-bridgeR (tubeMove u (a*bridgeX u) (a*bridgeY u)))/bridgeR (tubeMove u (a*bridgeX u) (a*bridgeY u)))*bridgeY (tubeMove u (a*bridgeX u) (a*bridgeY u)))=u
  rw [show bridgeR (tubeMove u (a*bridgeX u) (a*bridgeY u))=bridgeWStar-r from hR,
    show bridgeX (tubeMove u (a*bridgeX u) (a*bridgeY u))=a*bridgeX u from hX,
    show bridgeY (tubeMove u (a*bridgeX u) (a*bridgeY u))=a*bridgeY u from hY]
  rw [tubeMove_comp hu hx]
  have hmul (z : ℝ) : ((bridgeWStar-(bridgeWStar-r))/(bridgeWStar-r))*(a*z)=z := by
    have hrne : r≠0 := hu0.ne'
    have hsne : bridgeWStar-r≠0 := (sub_pos.mpr huW).ne'
    change ((bridgeWStar-(bridgeWStar-r))/(bridgeWStar-r))*(((bridgeWStar-r)/r)*z)=z
    field_simp [hrne,hsne]
    ring
  rw [hmul,hmul,tubeMove_agree hu]

private theorem rawGlue_smoothAt {u : Vec3} (hu0 : 0<bridgeR u) (huW : bridgeR u<bridgeWStar) :
    ContDiffAt ℝ ∞ rawGlueFwd u := by
  have hu := rhoSq_pos_of_tube (huW.trans (wStar_range.2.trans (by norm_num)))
  have hrho := rho_smoothAt hu
  have hrho0 : torusRho3 u≠0 := (Real.sqrt_pos.mpr hu).ne'
  have hr := bridgeR_smoothAt hu hu0
  have ha : ContDiffAt ℝ ∞ (fun u=>(bridgeWStar-bridgeR u)/bridgeR u) u :=
    (contDiffAt_const.sub hr).div hr hu0.ne'
  have hx := bridgeX_smoothAt hu
  have hy : ContDiffAt ℝ ∞ bridgeY u := (c3 2).contDiff.contDiffAt
  have hLam := ((contDiffAt_const (c:=(5000:ℝ))).add (ha.mul hx)).div hrho hrho0
  unfold rawGlueFwd tubeMove mkVec3
  exact (((hLam.mul (c3 0).contDiff.contDiffAt).smul contDiffAt_const).add
    ((hLam.mul (c3 1).contDiff.contDiffAt).smul contDiffAt_const)).add
    ((ha.mul hy).smul contDiffAt_const)

private def rawGlueSource : Set Vec3 := {u | bridgeWStar-20<bridgeR u ∧ bridgeR u<bridgeWStar-10}
private def rawGlueTarget : Set Vec3 := {u | 10<bridgeR u ∧ bridgeR u<20}

private theorem rawGlueSource_open : IsOpen rawGlueSource :=
  (isOpen_lt continuous_const bridgeR_continuous).inter (isOpen_lt bridgeR_continuous continuous_const)
private theorem rawGlueTarget_open : IsOpen rawGlueTarget :=
  (isOpen_lt continuous_const bridgeR_continuous).inter (isOpen_lt bridgeR_continuous continuous_const)
private theorem source_conditions {u : Vec3} (hu : u∈rawGlueSource) : 0<bridgeR u ∧ bridgeR u<bridgeWStar := by
  exact ⟨by linarith [hu.1,wStar_range.1],by linarith [hu.2]⟩
private theorem target_conditions {u : Vec3} (hu : u∈rawGlueTarget) : 0<bridgeR u ∧ bridgeR u<bridgeWStar := by
  exact ⟨by linarith [hu.1],by linarith [hu.2,wStar_range.1]⟩
private theorem rawGlue_source_target {u : Vec3} (hu : u∈rawGlueSource) : rawGlueFwd u∈rawGlueTarget := by
  rw [rawGlueTarget,Set.mem_ofPred_eq,(rawGlue_coordinates (source_conditions hu).1 (source_conditions hu).2).2.2.1]
  constructor <;> linarith [hu.1,hu.2]
private theorem rawGlue_target_source {u : Vec3} (hu : u∈rawGlueTarget) : rawGlueFwd u∈rawGlueSource := by
  rw [rawGlueSource,Set.mem_ofPred_eq,(rawGlue_coordinates (target_conditions hu).1 (target_conditions hu).2).2.2.1]
  constructor <;> linarith [hu.1,hu.2]

private def rawGlue : OpenPartialHomeomorph Vec3 Vec3 where
  toFun := rawGlueFwd
  invFun := rawGlueFwd
  source := rawGlueSource
  target := rawGlueTarget
  map_source' := fun _ hu=>rawGlue_source_target hu
  map_target' := fun _ hu=>rawGlue_target_source hu
  left_inv' := fun _ hu=>rawGlue_involutive (source_conditions hu).1 (source_conditions hu).2
  right_inv' := fun _ hu=>rawGlue_involutive (target_conditions hu).1 (target_conditions hu).2
  open_source := rawGlueSource_open
  open_target := rawGlueTarget_open
  continuousOn_toFun := fun _ hu=>(rawGlue_smoothAt (source_conditions hu).1 (source_conditions hu).2).continuousAt.continuousWithinAt
  continuousOn_invFun := fun _ hu=>(rawGlue_smoothAt (target_conditions hu).1 (target_conditions hu).2).continuousAt.continuousWithinAt

private abbrev Ω₁ := bridgeOmega1Set
private abbrev Ω₂ := bridgeOmega2Set
private instance omega1_conn : ConnectedSpace Ω₁ := isConnected_iff_connectedSpace.mp omega1_connected
private instance omega2_conn : ConnectedSpace Ω₂ := isConnected_iff_connectedSpace.mp omega2_connected

private def incl₁ : OpenPartialHomeomorph Ω₁ Vec3 :=
  bridgeOmega1_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
private def incl₂ : OpenPartialHomeomorph Ω₂ Vec3 :=
  bridgeOmega2_open.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

private theorem incl₁_source : incl₁.source=univ := rfl
private theorem incl₂_source : incl₂.source=univ := rfl
private theorem incl₁_target : incl₁.target=bridgeOmega1Set := by
  simp [incl₁,Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
private theorem incl₂_target : incl₂.target=bridgeOmega2Set := by
  simp [incl₂,Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
private theorem incl₁_apply (x : Ω₁) : incl₁ x=x.val := rfl
private theorem incl₂_apply (x : Ω₂) : incl₂ x=x.val := rfl
private theorem incl₁_inv {u : Vec3} (hu : u∈bridgeOmega1Set) : (incl₁.symm u).val=u :=
  incl₁.right_inv (incl₁_target.symm ▸ hu)
private theorem incl₂_inv {u : Vec3} (hu : u∈bridgeOmega2Set) : (incl₂.symm u).val=u :=
  incl₂.right_inv (incl₂_target.symm ▸ hu)

private theorem glueSource_subset : rawGlueSource⊆bridgeOmega1Set := fun _ h=>h.2
private theorem glueTarget_subset : rawGlueTarget⊆bridgeOmega2Set := by
  intro u hu
  refine ⟨hu.2,?_⟩
  intro h
  have h' := hu.1
  rw [h,puncture_radius] at h'
  norm_num at h'

private def bridgeGlueHomeo : OpenPartialHomeomorph Ω₁ Ω₂ :=
  (incl₁.trans rawGlue).trans incl₂.symm

private theorem bridgeGlue_source (x : Ω₁) :
    x∈bridgeGlueHomeo.source ↔ x.val∈rawGlueSource := by
  simp only [bridgeGlueHomeo,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    incl₁_source,incl₂_target,mem_inter_iff,mem_univ,true_and,Set.mem_preimage,incl₁_apply]
  change (x.val∈rawGlueSource ∧ rawGlueFwd x.val∈bridgeOmega2Set) ↔ _
  exact ⟨And.left,fun h=>⟨h,glueTarget_subset (rawGlue_source_target h)⟩⟩

private theorem bridgeGlue_target (y : Ω₂) :
    y∈bridgeGlueHomeo.target ↔ y.val∈rawGlueTarget := by
  simp only [bridgeGlueHomeo,OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,
    incl₂_source,incl₁_target,mem_inter_iff,mem_univ,true_and,Set.mem_preimage]
  change (y.val∈rawGlueTarget ∧ rawGlueFwd y.val∈bridgeOmega1Set) ↔ _
  exact ⟨And.left,fun h=>⟨h,glueSource_subset (rawGlue_target_source h)⟩⟩

private theorem bridgeGlue_apply {x : Ω₁} (hx : x∈bridgeGlueHomeo.source) :
    (bridgeGlueHomeo x).val=rawGlueFwd x.val := by
  exact incl₂_inv (glueTarget_subset (rawGlue_source_target ((bridgeGlue_source x).mp hx)))

private theorem bridgeGlue_inv {y : Ω₂} (hy : y∈bridgeGlueHomeo.target) :
    (bridgeGlueHomeo.symm y).val=rawGlueFwd y.val := by
  exact incl₁_inv (glueSource_subset (rawGlue_target_source ((bridgeGlue_target y).mp hy)))

private abbrev BridgeS := GlueSpace4 bridgeGlueHomeo
private abbrev in₁ : Ω₁→BridgeS := GlueSpace4.inl bridgeGlueHomeo
private abbrev in₂ : Ω₂→BridgeS := GlueSpace4.inr bridgeGlueHomeo

private theorem glue_nonempty : bridgeGlueHomeo.source.Nonempty := by
  let w:=bridgeWStar-15
  have hw : 0<w := by dsimp [w]; linarith [wStar_range.1]
  let u:=tubeParam 0 w 0
  have hu : bridgeR u=w := by
    unfold u
    rw [tubeParam_radius (by linarith)]
    simp [Real.sqrt_sq hw.le]
  have hu₁ : u∈bridgeOmega1Set := by change bridgeR u<_; rw [hu]; dsimp [w]; linarith
  refine ⟨⟨u,hu₁⟩,(bridgeGlue_source _).mpr ?_⟩
  change bridgeWStar-20<bridgeR u ∧ bridgeR u<bridgeWStar-10
  rw [hu]
  dsimp [w]
  constructor <;> linarith

private instance bridge_conn : ConnectedSpace BridgeS := GlueSpace4.connectedSpace _ glue_nonempty

private instance bridge_t2 : T2Space BridgeS := by
  apply GlueSpace4.t2Space_of_no_unpaired_limit
  intro xs x y hxs hx hy
  have Hx : Tendsto (fun n=>(xs n).val) atTop (𝓝 x.val) :=
    (continuous_subtype_val.continuousAt).tendsto.comp hx
  have Hy : Tendsto (fun n=>(bridgeGlueHomeo (xs n)).val) atTop (𝓝 y.val) :=
    (continuous_subtype_val.continuousAt).tendsto.comp hy
  have hseq (n : ℕ) : bridgeR ((bridgeGlueHomeo (xs n)).val)=bridgeWStar-bridgeR ((xs n).val) := by
    rw [bridgeGlue_apply (hxs n)]
    exact (rawGlue_coordinates (source_conditions ((bridgeGlue_source _).mp (hxs n))).1
      (source_conditions ((bridgeGlue_source _).mp (hxs n))).2).2.2.1
  have h₁ : Tendsto (fun n=>bridgeR ((bridgeGlueHomeo (xs n)).val)) atTop (𝓝 (bridgeR y.val)) :=
    bridgeR_continuous.continuousAt.tendsto.comp Hy
  have h₂ : Tendsto (fun n=>bridgeWStar-bridgeR ((xs n).val)) atTop (𝓝 (bridgeWStar-bridgeR x.val)) :=
    tendsto_const_nhds.sub (bridgeR_continuous.continuousAt.tendsto.comp Hx)
  have hR : bridgeR y.val=bridgeWStar-bridgeR x.val :=
    tendsto_nhds_unique h₁ (h₂.congr (fun n=>(hseq n).symm))
  have hx₁ : bridgeR x.val<bridgeWStar-10 := x.property
  have hy₂ : bridgeR y.val<20 := y.property.1
  have hsrc : x∈bridgeGlueHomeo.source := (bridgeGlue_source x).mpr ⟨by linarith, hx₁⟩
  refine ⟨hsrc,?_⟩
  exact tendsto_nhds_unique ((bridgeGlueHomeo.continuousOn.continuousAt
    (bridgeGlueHomeo.open_source.mem_nhds hsrc)).tendsto.comp hx) hy

private def leftOpen : OpenPartialHomeomorph Ω₁ BridgeS :=
  (GlueSpace4.inl_isOpenEmbedding bridgeGlueHomeo).toOpenPartialHomeomorph in₁
private def rightOpen : OpenPartialHomeomorph Ω₂ BridgeS :=
  (GlueSpace4.inr_isOpenEmbedding bridgeGlueHomeo).toOpenPartialHomeomorph in₂

private theorem leftOpen_source : leftOpen.source=univ := rfl
private theorem rightOpen_source : rightOpen.source=univ := rfl
private theorem leftOpen_target : leftOpen.target=range in₁ :=
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
private theorem rightOpen_target : rightOpen.target=range in₂ :=
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
private theorem leftOpen_apply (x : Ω₁) : leftOpen x=in₁ x := rfl
private theorem rightOpen_apply (x : Ω₂) : rightOpen x=in₂ x := rfl

private def bridgeChart₁ : OpenPartialHomeomorph BridgeS Vec3 := leftOpen.symm.trans incl₁
private def bridgeChart₂ : OpenPartialHomeomorph BridgeS Vec3 := rightOpen.symm.trans incl₂

private theorem bridgeChart₁_source : bridgeChart₁.source=range in₁ := by
  simp [bridgeChart₁,leftOpen_target,incl₁_source]
private theorem bridgeChart₂_source : bridgeChart₂.source=range in₂ := by
  simp [bridgeChart₂,rightOpen_target,incl₂_source]
private theorem bridgeChart₁_target : bridgeChart₁.target=bridgeOmega1Set := by
  simp [bridgeChart₁,leftOpen_source,incl₁_target]
private theorem bridgeChart₂_target : bridgeChart₂.target=bridgeOmega2Set := by
  simp [bridgeChart₂,rightOpen_source,incl₂_target]

private theorem bridgeChart₁_at (x : Ω₁) : bridgeChart₁ (in₁ x)=x.val := by
  change (leftOpen.symm (leftOpen x)).val=_
  rw [leftOpen.left_inv (leftOpen_source.symm ▸ mem_univ _)]
private theorem bridgeChart₂_at (x : Ω₂) : bridgeChart₂ (in₂ x)=x.val := by
  change (rightOpen.symm (rightOpen x)).val=_
  rw [rightOpen.left_inv (rightOpen_source.symm ▸ mem_univ _)]

private theorem bridgeChart₁_inverse {u : Vec3} (hu : u∈bridgeOmega1Set) :
    bridgeChart₁.symm u=in₁ ⟨u,hu⟩ := by
  change in₁ (incl₁.symm u)=_
  congr 1
  exact Subtype.ext (incl₁_inv hu)
private theorem bridgeChart₂_inverse {u : Vec3} (hu : u∈bridgeOmega2Set) :
    bridgeChart₂.symm u=in₂ ⟨u,hu⟩ := by
  change in₂ (incl₂.symm u)=_
  congr 1
  exact Subtype.ext (incl₂_inv hu)

private instance bridgeCharted : ChartedSpace Vec3 BridgeS := by
  classical
  refine { atlas:={bridgeChart₁,bridgeChart₂}
           chartAt:=fun p=>if p∈range in₁ then bridgeChart₁ else bridgeChart₂
           mem_chart_source:=?_
           chart_mem_atlas:=?_ }
  · intro p
    split_ifs with hp
    · exact bridgeChart₁_source.symm ▸ hp
    · rw [bridgeChart₂_source]
      exact ((GlueSpace4.range_inl_union_range_inr bridgeGlueHomeo).symm ▸ mem_univ p).resolve_left hp
  · intro p
    split_ifs <;> simp

private theorem transition_source :
    (bridgeChart₁.symm.trans bridgeChart₂).source=rawGlueSource := by
  ext u
  constructor
  · intro hu
    have h₁ : u∈bridgeChart₁.target := hu.1
    have hu₁ : u∈bridgeOmega1Set := bridgeChart₁_target ▸ h₁
    have h₂ : bridgeChart₁.symm u∈bridgeChart₂.source := hu.2
    have h₂' : bridgeChart₁.symm u∈range in₂ := bridgeChart₂_source ▸ h₂
    obtain ⟨y,hy⟩:=h₂'
    have he : in₁ ⟨u,hu₁⟩=in₂ y := (bridgeChart₁_inverse hu₁).symm.trans hy.symm
    have hx := (GlueSpace4.inl_eq_inr_iff bridgeGlueHomeo (⟨u,hu₁⟩:Ω₁) y).mp he
    exact (bridgeGlue_source ⟨u,hu₁⟩).mp hx.1
  · intro hu
    have hu₁ : u∈bridgeOmega1Set := glueSource_subset hu
    let x : Ω₁ := ⟨u,hu₁⟩
    have hx : x∈bridgeGlueHomeo.source := (bridgeGlue_source x).mpr hu
    have he : in₁ x=in₂ (bridgeGlueHomeo x) :=
      (GlueSpace4.inl_eq_inr_iff bridgeGlueHomeo x (bridgeGlueHomeo x)).mpr ⟨hx,rfl⟩
    have h₂ : bridgeChart₁.symm u∈range in₂ :=
      ⟨bridgeGlueHomeo x,he.symm.trans (bridgeChart₁_inverse hu₁).symm⟩
    exact ⟨bridgeChart₁_target.symm ▸ hu₁,bridgeChart₂_source.symm ▸ h₂⟩

private theorem transition_eq :
    OpenPartialHomeomorph.EqOnSource (bridgeChart₁.symm.trans bridgeChart₂) rawGlue := by
  refine ⟨transition_source,?_⟩
  intro u hu
  have hu' : u∈rawGlueSource := transition_source ▸ hu
  have hu₁:=glueSource_subset hu'
  have hx : (⟨u,hu₁⟩:Ω₁)∈bridgeGlueHomeo.source := (bridgeGlue_source _).mpr hu'
  change bridgeChart₂ (bridgeChart₁.symm u)=rawGlueFwd u
  rw [bridgeChart₁_inverse hu₁]
  have he : in₁ ⟨u,hu₁⟩=in₂ (bridgeGlueHomeo ⟨u,hu₁⟩) :=
    (GlueSpace4.inl_eq_inr_iff _ _ _).mpr ⟨hx,rfl⟩
  rw [he,bridgeChart₂_at,bridgeGlue_apply hx]

private theorem rawGlue_groupoid : rawGlue∈contDiffGroupoid ∞ I₃ := by
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
  have hF : ContDiffOn ℝ ∞ rawGlueFwd rawGlueSource := fun _ h=>
    (rawGlue_smoothAt (source_conditions h).1 (source_conditions h).2).contDiffWithinAt
  have hG : ContDiffOn ℝ ∞ rawGlueFwd rawGlueTarget := fun _ h=>
    (rawGlue_smoothAt (target_conditions h).1 (target_conditions h).2).contDiffWithinAt
  constructor
  · simp only [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
      Function.comp_id,Function.id_comp,preimage_id,range_id,Set.inter_univ]
    change ContDiffOn ℝ ∞ rawGlueFwd rawGlueSource
    exact hF
  · simp only [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
      Function.comp_id,Function.id_comp,preimage_id,range_id,Set.inter_univ]
    change ContDiffOn ℝ ∞ rawGlueFwd rawGlueTarget
    exact hG

private instance bridgeManifold : IsManifold I₃ ∞ BridgeS := by
  refine { compatible:=?_ }
  intro c d hc hd
  have hc' : c=bridgeChart₁ ∨ c=bridgeChart₂ := by change c∈({bridgeChart₁,bridgeChart₂}:Set _) at hc; simpa using hc
  have hd' : d=bridgeChart₁ ∨ d=bridgeChart₂ := by change d∈({bridgeChart₁,bridgeChart₂}:Set _) at hd; simpa using hd
  have h12 : bridgeChart₁.symm.trans bridgeChart₂∈contDiffGroupoid ∞ I₃ :=
    (contDiffGroupoid ∞ I₃).mem_of_eqOnSource rawGlue_groupoid transition_eq
  rcases hc' with rfl|rfl <;> rcases hd' with rfl|rfl
  · exact symm_trans_mem_contDiffGroupoid _
  · exact h12
  · exact (contDiffGroupoid ∞ I₃).symm h12
  · exact symm_trans_mem_contDiffGroupoid _

private theorem chart₁_atlas : bridgeChart₁∈IsManifold.maximalAtlas I₃ ∞ BridgeS :=
  (contDiffGroupoid ∞ I₃).subset_maximalAtlas (by change _∈({bridgeChart₁,bridgeChart₂}:Set _); simp)
private theorem chart₂_atlas : bridgeChart₂∈IsManifold.maximalAtlas I₃ ∞ BridgeS :=
  (contDiffGroupoid ∞ I₃).subset_maximalAtlas (by change _∈({bridgeChart₁,bridgeChart₂}:Set _); simp)

private def πBridge : BridgeS→Circle :=
  Quotient.lift (Sum.elim (fun x:Ω₁=>torusCircleProj3 x.val) (fun y:Ω₂=>torusCircleProj3 y.val))
    (by
      intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg (fun x:Ω₁=>torusCircleProj3 x.val) h
        | inr y =>
          have H := (GlueSpace4.inl_eq_inr_iff bridgeGlueHomeo x y).mp (Quotient.sound h)
          change torusCircleProj3 x.val=torusCircleProj3 y.val
          rw [←H.2,bridgeGlue_apply H.1]
          exact (rawGlue_coordinates (source_conditions ((bridgeGlue_source _).mp H.1)).1
            (source_conditions ((bridgeGlue_source _).mp H.1)).2).2.2.2.symm
      | inr x =>
        cases y with
        | inl y =>
          have H := (GlueSpace4.inl_eq_inr_iff bridgeGlueHomeo y x).mp (Quotient.sound h).symm
          change torusCircleProj3 x.val=torusCircleProj3 y.val
          rw [←H.2,bridgeGlue_apply H.1]
          exact (rawGlue_coordinates (source_conditions ((bridgeGlue_source _).mp H.1)).1
            (source_conditions ((bridgeGlue_source _).mp H.1)).2).2.2.2
        | inr y => exact congrArg (fun y:Ω₂=>torusCircleProj3 y.val) h)

private theorem πBridge_cont : Continuous πBridge := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply Continuous.sumElim
  · exact continuousOn_torusCircleProj3.comp_continuous continuous_subtype_val
      (fun x=>rhoSq_pos_of_tube ((show bridgeR x.val<bridgeWStar-10 from x.property).trans
        (by linarith [wStar_range.2])))
  · exact continuousOn_torusCircleProj3.comp_continuous continuous_subtype_val
      (fun y=>rhoSq_pos_of_tube ((show bridgeR y.val<20 from y.property.1).trans (by norm_num)))

/-! ### 3. Solid torus and punctured Cartesian collar -/

private theorem tubeCompact {a : ℝ} (ha : 0≤a) :
    IsCompact {u : Vec3 | bridgeR u≤a} := by
  apply (isCompact_closedBall (0:Vec3) (5000+2*a)).of_isClosed_subset
    (isClosed_le bridgeR_continuous continuous_const)
  intro u hu
  change bridgeR u≤a at hu
  have hX := (abs_le.mp ((minorX_le_radius u).trans hu)).2
  have hY := (minorY_le_radius u).trans hu
  have hρ : torusRho3 u≤5000+a := by unfold bridgeX at hX; linarith
  have hρ0:=rho_nonneg u
  have hn:=vec3_norm_sq u
  have hρsq:=rho_sq u
  unfold torusRhoSq3 at hρsq
  have hy2 : (u 2)^2≤a^2 := by
    change |u 2|≤a at hY
    nlinarith [sq_abs (u 2),abs_nonneg (u 2)]
  have hρ2 : (torusRho3 u)^2≤(5000+a)^2 := by nlinarith
  rw [mem_closedBall,dist_zero_right]
  nlinarith [norm_nonneg u,mul_nonneg ha (show 0≤(5000:ℝ) by norm_num)]

private theorem tubeMove_smoothAt {f g : Vec3→ℝ} {u : Vec3} (hu : 0<torusRhoSq3 u)
    (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g u) :
    ContDiffAt ℝ ∞ (fun X=>tubeMove X (f X) (g X)) u := by
  have hLam := ((contDiffAt_const (c:=(5000:ℝ))).add hf).div (rho_smoothAt hu) (Real.sqrt_pos.mpr hu).ne'
  unfold tubeMove mkVec3
  exact (((hLam.mul (c3 0).contDiff.contDiffAt).smul contDiffAt_const).add
    ((hLam.mul (c3 1).contDiff.contDiffAt).smul contDiffAt_const)).add (hg.smul contDiffAt_const)

private def northSource : Set Vec3 := {u | bridgeRSq u<35/16}
private def northForward (u : Vec3) : Vec3 := tubeMove u (bridgeX u-4990) (bridgeY u)
private def northBackward (v : Vec3) : Vec3 := tubeMove v (torusX3 v) (torusY3 v)

private theorem northSource_radius {u : Vec3} (hu : u∈northSource) : bridgeR u<3/2 := by
  have H:=bridgeR_sq u
  change bridgeRSq u<35/16 at hu
  nlinarith [bridgeR_nonneg u]
private theorem northSource_subset : northSource⊆bridgeOmega1Set := fun u hu=>
  (northSource_radius hu).trans (by linarith [wStar_range.1])

private theorem northForward_props {u : Vec3} (hu : u∈northSource) :
    torusX3 (northForward u)=bridgeX u ∧ torusY3 (northForward u)=bridgeY u ∧
    torusRho3 (northForward u)=10+bridgeX u ∧ northForward u∈torusBaseSet3 ∧
    torusCircleProj3 (northForward u)=torusCircleProj3 u := by
  have hr:=northSource_radius hu
  have huρ:=rho_pos_of_tube (hr.trans (by norm_num))
  have hx : 0<5000+(bridgeX u-4990) := by linarith [neg_abs_le (bridgeX u),minorX_le_radius u]
  have hρ:=tubeMove_rho (y:=bridgeY u) huρ hx
  have hρ' : torusRho3 (northForward u)=10+bridgeX u := by unfold northForward; rw [hρ]; ring
  have hX' : torusX3 (northForward u)=bridgeX u := by unfold torusX3; rw [hρ']; ring
  have hY' : torusY3 (northForward u)=bridgeY u := by simp [torusY3,northForward,tubeMove]
  refine ⟨hX',hY',hρ',?_,tubeMove_circle huρ hx⟩
  change torusRSm3 (northForward u)<3/2
  unfold torusRSm3 torusRSmSq3
  rw [hX',hY']
  change bridgeRSq u<35/16 at hu
  unfold bridgeRSq at hu
  have H : 1/16+bridgeX u^2+bridgeY u^2<(3/2:ℝ)^2 := by linarith
  exact (Real.sqrt_lt_sqrt (by positivity) H).trans_le (by rw [Real.sqrt_sq (by norm_num)])

private theorem northBackward_props {v : Vec3} (hv : v∈torusBaseSet3) :
    bridgeX (northBackward v)=torusX3 v ∧ bridgeY (northBackward v)=torusY3 v ∧
    northBackward v∈northSource ∧ torusCircleProj3 (northBackward v)=torusCircleProj3 v := by
  have hr:=torusRho3_gt_of_rSm_lt hv
  have hvρ : 0<torusRho3 v := by linarith
  have hx : 0<5000+torusX3 v := by unfold torusX3; linarith
  have hX := tubeMove_x (y:=torusY3 v) hvρ hx
  have hY := tubeMove_y v (torusX3 v) (torusY3 v)
  refine ⟨hX,hY,?_,tubeMove_circle hvρ hx⟩
  change bridgeRSq (northBackward v)<35/16
  unfold bridgeRSq northBackward
  rw [hX,hY]
  have hsq : (torusRSm3 v)^2=torusRSmSq3 v := Real.sq_sqrt (by unfold torusRSmSq3; positivity)
  change torusRSm3 v<3/2 at hv
  have h₀ : 0≤torusRSm3 v := Real.sqrt_nonneg _
  unfold torusRSmSq3 at hsq
  nlinarith

private theorem north_left_inv {u : Vec3} (hu : u∈northSource) :
    northBackward (northForward u)=u := by
  obtain ⟨hX,hY,_,_,_⟩:=northForward_props hu
  have hρu:=rho_pos_of_tube ((northSource_radius hu).trans (by norm_num))
  have hx : 0<5000+(bridgeX u-4990) := by linarith [neg_abs_le (bridgeX u),minorX_le_radius u,northSource_radius hu]
  unfold northBackward
  rw [hX,hY]
  change tubeMove (tubeMove u (bridgeX u-4990) (bridgeY u)) (bridgeX u) (bridgeY u)=u
  rw [tubeMove_comp hρu hx,tubeMove_agree hρu]

private theorem north_right_inv {v : Vec3} (hv : v∈torusBaseSet3) :
    northForward (northBackward v)=v := by
  obtain ⟨hX,hY,_,_⟩:=northBackward_props hv
  have hr:=torusRho3_gt_of_rSm_lt hv
  have hvρ : 0<torusRho3 v := by linarith
  have hx : 0<5000+torusX3 v := by unfold torusX3; linarith
  unfold northForward
  rw [hX,hY]
  change tubeMove (tubeMove v (torusX3 v) (torusY3 v)) (torusX3 v-4990) (torusY3 v)=v
  rw [tubeMove_comp hvρ hx]
  have he : torusX3 v-4990=bridgeX v := by unfold torusX3 bridgeX; ring
  rw [he]
  exact tubeMove_agree hvρ

private theorem northForward_smooth {u : Vec3} (hu : u∈northSource) :
    ContDiffAt ℝ ∞ northForward u := by
  have hρ:=rhoSq_pos_of_tube ((northSource_radius hu).trans (by norm_num))
  exact tubeMove_smoothAt hρ ((bridgeX_smoothAt hρ).sub contDiffAt_const) (c3 2).contDiff.contDiffAt
private theorem northBackward_smooth {v : Vec3} (hv : v∈torusBaseSet3) :
    ContDiffAt ℝ ∞ northBackward v := by
  have hρ : 0<torusRhoSq3 v := by
    rw [←rho_sq]
    exact sq_pos_of_pos ((by norm_num : (0:ℝ)<17/2).trans (torusRho3_gt_of_rSm_lt hv).1)
  exact tubeMove_smoothAt hρ ((rho_smoothAt hρ).sub contDiffAt_const) (c3 2).contDiff.contDiffAt

private def northRaw : OpenPartialHomeomorph Vec3 Vec3 where
  toFun:=northForward
  invFun:=northBackward
  source:=northSource
  target:=torusBaseSet3
  map_source' := fun _ hu=>(northForward_props hu).2.2.2.1
  map_target' := fun _ hv=>(northBackward_props hv).2.2.1
  left_inv' := fun _ hu=>north_left_inv hu
  right_inv' := fun _ hv=>north_right_inv hv
  open_source:=isOpen_lt bridgeRSq_continuous continuous_const
  open_target:=isOpen_torusBaseSet3
  continuousOn_toFun:=fun _ hu=>(northForward_smooth hu).continuousAt.continuousWithinAt
  continuousOn_invFun:=fun _ hv=>(northBackward_smooth hv).continuousAt.continuousWithinAt

private theorem chart_trans_atlas {c : OpenPartialHomeomorph BridgeS Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ BridgeS) (d : OpenPartialHomeomorph Vec3 Vec3)
    (hd : ∀ x∈d.source,ContDiffAt ℝ ∞ d x)
    (hi : ∀ x∈d.target,ContDiffAt ℝ ∞ d.symm x) :
    c.trans d∈IsManifold.maximalAtlas I₃ ∞ BridgeS := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro p hp
    exact ((hd _ hp.2).contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas hc hp.1)).contMDiffWithinAt
  · intro X hX
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hc hX.2).comp X (hi _ hX.1).contMDiffAt).contMDiffWithinAt

private def cTor : OpenPartialHomeomorph BridgeS Vec3 := bridgeChart₁.trans northRaw
private theorem cTor_atlas : cTor∈IsManifold.maximalAtlas I₃ ∞ BridgeS :=
  chart_trans_atlas chart₁_atlas northRaw (fun _=>northForward_smooth) (fun _=>northBackward_smooth)
private theorem cTor_target : cTor.target=torusBaseSet3 := by
  ext X
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h,bridgeChart₁_target.symm ▸ northSource_subset (northBackward_props h).2.2.1⟩

private def KCore : Set BridgeS := bridgeChart₁.symm '' {u:Vec3 | bridgeR u≤2}
private theorem KCore_compact : IsCompact KCore := by
  have hSub : {u:Vec3 | bridgeR u≤2}⊆bridgeChart₁.target := by
    intro u hu
    rw [bridgeChart₁_target]
    exact (show bridgeR u≤2 from hu).trans_lt (by linarith [wStar_range.1])
  exact (tubeCompact (by norm_num : (0:ℝ)≤2)).image_of_continuousOn
    (bridgeChart₁.continuousOn_invFun.mono hSub)
private theorem cTor_sub_core : cTor.source⊆KCore := by
  intro p hp
  have h₁ : p∈bridgeChart₁.source := hp.1
  have h₂ : bridgeChart₁ p∈northSource := hp.2
  exact ⟨bridgeChart₁ p,(northSource_radius h₂).le.trans (by norm_num),bridgeChart₁.left_inv h₁⟩
private theorem π_cTor_ring (θ : ℝ) :
    πBridge (cTor.symm (mkVec3 (10*Real.cos θ) (10*Real.sin θ) 0))=Circle.exp θ := by
  let v:=mkVec3 (10*Real.cos θ) (10*Real.sin θ) 0
  have hv : v∈torusBaseSet3 := by
    have h := torusPolarVec3_props (x:=0) (y:=0) (by norm_num) θ
    have he : torusPolarVec3 0 0 θ=v := by simp [torusPolarVec3,v]
    rw [he] at h
    exact h.2.2.2.2.2.trans (by norm_num)
  have hu:=northSource_subset (northBackward_props hv).2.2.1
  change πBridge (bridgeChart₁.symm (northBackward v))=_
  rw [bridgeChart₁_inverse hu]
  change torusCircleProj3 (northBackward v)=_
  rw [(northBackward_props hv).2.2.2]
  exact torusCircleProj3_ring θ

private def flatForward (c s : ℝ) (u : Vec3) : Vec3 :=
  mkVec3 (bridgeX u) (bridgeY u) (5*rotPhi c s u)
private def flatBackward (c s : ℝ) (Y : Vec3) : Vec3 :=
  let r:=5000+Y 0
  let θ:=Y 2/5
  let A:=r*Real.cos θ
  let B:=r*Real.sin θ
  mkVec3 (c*A-s*B) (s*A+c*B) (Y 1)
private def flatSource (c s : ℝ) : Set Vec3 := {u | 0<rotXi c s u}
private def flatTarget : Set Vec3 := {Y | 0<5000+Y 0 ∧ |Y 2|<5*(Real.pi/2)}

private theorem rotXi_smooth (c s : ℝ) : ContDiff ℝ ∞ (rotXi c s) := by
  unfold rotXi
  exact (contDiff_const.mul (c3 0).contDiff).add (contDiff_const.mul (c3 1).contDiff)
private theorem rotEta_smooth (c s : ℝ) : ContDiff ℝ ∞ (rotEta c s) := by
  unfold rotEta
  exact (contDiff_const.mul (c3 0).contDiff).add (contDiff_const.mul (c3 1).contDiff)
private theorem rotPhi_smoothAt {c s : ℝ} {u : Vec3} (hu : 0<rotXi c s u) :
    ContDiffAt ℝ ∞ (rotPhi c s) u :=
  Real.contDiff_arctan.contDiffAt.comp u ((rotEta_smooth c s).contDiffAt.div (rotXi_smooth c s).contDiffAt hu.ne')

private theorem flatSource_rho {c s : ℝ} (hcs : c^2+s^2=1) {u : Vec3} (hu : u∈flatSource c s) :
    0<torusRhoSq3 u := by
  rw [←rotXi_sq_add_rotEta_sq hcs u]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg _)

private theorem flatForward_smooth {c s : ℝ} (hcs : c^2+s^2=1) {u : Vec3} (hu : u∈flatSource c s) :
    ContDiffAt ℝ ∞ (flatForward c s) u := by
  unfold flatForward mkVec3
  exact (((bridgeX_smoothAt (flatSource_rho hcs hu)).smul contDiffAt_const).add
    ((c3 2).contDiff.contDiffAt.smul contDiffAt_const)).add
    ((contDiffAt_const.mul (rotPhi_smoothAt hu)).smul contDiffAt_const)

private theorem flatBackward_smooth (c s : ℝ) : ContDiff ℝ ∞ (flatBackward c s) := by
  unfold flatBackward
  apply contDiff_mkVec3 <;> fun_prop

private theorem flatForward_target {c s : ℝ} (hcs : c^2+s^2=1) {u : Vec3} (hu : u∈flatSource c s) :
    flatForward c s u∈flatTarget := by
  change 0<5000+flatForward c s u 0 ∧ |flatForward c s u 2|<_
  simp only [flatForward,mkVec3_zero,mkVec3_two]
  refine ⟨?_,?_⟩
  · unfold bridgeX
    have H:=Real.sqrt_pos.mpr (flatSource_rho hcs hu)
    change 0<torusRho3 u at H
    linarith
  · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤5)]
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩

private theorem flatBackward_props {c s : ℝ} (hcs : c^2+s^2=1) {Y : Vec3} (hY : Y∈flatTarget) :
    rotXi c s (flatBackward c s Y)=(5000+Y 0)*Real.cos (Y 2/5) ∧
    rotEta c s (flatBackward c s Y)=(5000+Y 0)*Real.sin (Y 2/5) ∧
    torusRho3 (flatBackward c s Y)=5000+Y 0 ∧ flatBackward c s Y∈flatSource c s ∧
    rotPhi c s (flatBackward c s Y)=Y 2/5 := by
  let r:=5000+Y 0
  let θ:=Y 2/5
  let A:=r*Real.cos θ
  let B:=r*Real.sin θ
  have hr : 0<r := hY.1
  have hθ : -(Real.pi/2)<θ ∧ θ<Real.pi/2 := by
    have h:=abs_lt.mp hY.2
    dsimp [θ]; constructor<;>linarith [h.1,h.2]
  have hXi : rotXi c s (flatBackward c s Y)=A := by
    unfold rotXi flatBackward
    simp only [mkVec3_zero,mkVec3_one]
    change c*(c*A-s*B)+s*(s*A+c*B)=A
    calc _=(c^2+s^2)*A := by ring
         _=_ := by rw [hcs,one_mul]
  have hEta : rotEta c s (flatBackward c s Y)=B := by
    unfold rotEta flatBackward
    simp only [mkVec3_zero,mkVec3_one]
    change -s*(c*A-s*B)+c*(s*A+c*B)=B
    calc _=(c^2+s^2)*B := by ring
         _=_ := by rw [hcs,one_mul]
  have hρ : torusRho3 (flatBackward c s Y)=r := by
    unfold torusRho3
    rw [←rotXi_sq_add_rotEta_sq hcs (flatBackward c s Y),hXi,hEta]
    have H : A^2+B^2=r^2 := by
      dsimp [A,B]
      calc _=r^2*(Real.cos θ^2+Real.sin θ^2) := by ring
           _=_ := by rw [Real.cos_sq_add_sin_sq,mul_one]
    rw [H,Real.sqrt_sq hr.le]
  have hXiPos : 0<rotXi c s (flatBackward c s Y) := by
    rw [hXi]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo hθ)
  have hφ : rotPhi c s (flatBackward c s Y)=θ := by
    unfold rotPhi
    rw [hXi,hEta]
    have htan : B/A=Real.tan θ := by
      dsimp [B,A]
      rw [mul_div_mul_left _ _ hr.ne',Real.tan_eq_sin_div_cos]
    rw [htan,Real.arctan_tan hθ.1 hθ.2]
  exact ⟨hXi,hEta,hρ,hXiPos,hφ⟩

private theorem flat_left_inv {c s : ℝ} (hcs : c^2+s^2=1) {u : Vec3} (hu : u∈flatSource c s) :
    flatBackward c s (flatForward c s u)=u := by
  have hxi : 0<rotXi c s u := hu
  have hρsq:=flatSource_rho hcs hu
  have hρ : 0<torusRho3 u := Real.sqrt_pos.mpr hρsq
  have hrad : Real.sqrt (1+(rotEta c s u/rotXi c s u)^2)=torusRho3 u/rotXi c s u := by
    have H : 1+(rotEta c s u/rotXi c s u)^2=torusRhoSq3 u/(rotXi c s u)^2 := by
      rw [←rotXi_sq_add_rotEta_sq hcs u]
      field_simp [hxi.ne']
    rw [H,Real.sqrt_div hρsq.le,Real.sqrt_sq hxi.le]
    rfl
  have hcos : torusRho3 u*Real.cos (rotPhi c s u)=rotXi c s u := by
    unfold rotPhi
    rw [Real.cos_arctan,hrad]
    field_simp [hxi.ne',hρ.ne']
  have hsin : torusRho3 u*Real.sin (rotPhi c s u)=rotEta c s u := by
    unfold rotPhi
    rw [Real.sin_arctan,hrad]
    field_simp [hxi.ne',hρ.ne']
  have hX : 5000+flatForward c s u 0=torusRho3 u := by simp [flatForward,bridgeX]
  have hZ : flatForward c s u 2/5=rotPhi c s u := by simp [flatForward]
  unfold flatBackward
  dsimp only
  rw [hX,hZ,hcos,hsin]
  apply PiLp.ext; intro i; fin_cases i
  · change (mkVec3 (c*rotXi c s u-s*rotEta c s u) (s*rotXi c s u+c*rotEta c s u) (flatForward c s u 1)) 0=u 0
    rw [mkVec3_zero]
    unfold rotXi rotEta
    calc _=(c^2+s^2)*u 0 := by ring
         _=_ := by rw [hcs,one_mul]
  · change (mkVec3 (c*rotXi c s u-s*rotEta c s u) (s*rotXi c s u+c*rotEta c s u) (flatForward c s u 1)) 1=u 1
    rw [mkVec3_one]
    unfold rotXi rotEta
    calc _=(c^2+s^2)*u 1 := by ring
         _=_ := by rw [hcs,one_mul]
  · simp [flatForward,bridgeY]

private theorem flat_right_inv {c s : ℝ} (hcs : c^2+s^2=1) {Y : Vec3} (hY : Y∈flatTarget) :
    flatForward c s (flatBackward c s Y)=Y := by
  obtain ⟨_,_,hρ,_,hφ⟩:=flatBackward_props hcs hY
  unfold flatForward bridgeX bridgeY
  rw [hρ,hφ]
  apply PiLp.ext; intro i
  fin_cases i
  · simp [flatBackward]
  · simp [flatBackward]
  · simp [flatBackward]; ring

private def flatRaw (c s : ℝ) (hcs : c^2+s^2=1) : OpenPartialHomeomorph Vec3 Vec3 where
  toFun:=flatForward c s
  invFun:=flatBackward c s
  source:=flatSource c s
  target:=flatTarget
  map_source' := fun _ hu=>flatForward_target hcs hu
  map_target' := fun _ hY=>(flatBackward_props hcs hY).2.2.2.1
  left_inv' := fun _ hu=>flat_left_inv hcs hu
  right_inv' := fun _ hY=>flat_right_inv hcs hY
  open_source:=isOpen_lt continuous_const (rotXi_smooth c s).continuous
  open_target:=(isOpen_lt continuous_const (continuous_const.add (c3 0).continuous)).inter
    (isOpen_lt ((c3 2).continuous.abs) continuous_const)
  continuousOn_toFun:=fun _ hu=>(flatForward_smooth hcs hu).continuousAt.continuousWithinAt
  continuousOn_invFun:=(flatBackward_smooth c s).continuous.continuousOn

private theorem flatBackward_radius {c s : ℝ} (hcs : c^2+s^2=1) {Y : Vec3} (hY : Y∈flatTarget) :
    bridgeRSq (flatBackward c s Y)=Y 0^2+Y 1^2 := by
  obtain ⟨_,_,hρ,_,_⟩:=flatBackward_props hcs hY
  unfold bridgeRSq bridgeX bridgeY
  rw [hρ]
  simp [flatBackward]

private theorem flatBackward_rhoBound {c s : ℝ} (hcs : c^2+s^2=1) {Y : Vec3} (hY : Y∈flatTarget) :
    bridgeR (flatBackward c s Y)≤‖Y‖ := by
  have H:=bridgeR_sq (flatBackward c s Y)
  rw [flatBackward_radius hcs hY] at H
  nlinarith [vec3_norm_sq Y,bridgeR_nonneg (flatBackward c s Y),norm_nonneg Y,sq_nonneg (Y 2)]

private def punctBall : Set Vec3 := {Y | 0<‖Y‖ ∧ ‖Y‖<7}
private theorem punctBall_open : IsOpen punctBall :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem coord_abs_le_norm (Y : Vec3) (i : Fin 3) : |Y i|≤‖Y‖ := by
  have H:=vec3_norm_sq Y
  fin_cases i
  · change |Y 0|≤‖Y‖
    nlinarith [sq_abs (Y 0),abs_nonneg (Y 0),norm_nonneg Y,sq_nonneg (Y 1),sq_nonneg (Y 2)]
  · change |Y 1|≤‖Y‖
    nlinarith [sq_abs (Y 1),abs_nonneg (Y 1),norm_nonneg Y,sq_nonneg (Y 0),sq_nonneg (Y 2)]
  · change |Y 2|≤‖Y‖
    nlinarith [sq_abs (Y 2),abs_nonneg (Y 2),norm_nonneg Y,sq_nonneg (Y 0),sq_nonneg (Y 1)]

private theorem closedBall7_flatTarget : Metric.closedBall (0:Vec3) 7⊆flatTarget := by
  intro Y hY
  have h : ‖Y‖≤7 := by simpa [mem_closedBall,dist_zero_right] using hY
  refine ⟨?_,?_⟩
  · linarith [neg_abs_le (Y 0),coord_abs_le_norm Y 0]
  · linarith [coord_abs_le_norm Y 2,Real.pi_gt_three]

private abbrev southFlat : OpenPartialHomeomorph Vec3 Vec3 := flatRaw 1 0 (by norm_num)
private abbrev puncInv := flatBackward 1 0
private abbrev puncFwd := flatForward 1 0

private theorem puncInv_zero : puncInv (0:Vec3)=bridgePStar := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [puncInv,flatBackward,bridgePStar]
private theorem puncStar_in_source : bridgePStar∈flatSource 1 0 := by
  unfold flatSource rotXi bridgePStar
  simp
private theorem puncFwd_star : puncFwd bridgePStar=0 := by
  rw [←puncInv_zero]
  exact flat_right_inv (by norm_num) (closedBall7_flatTarget (mem_closedBall_self (by norm_num)))

private theorem puncInv_mem_omega2 {Y : Vec3} (hY : Y∈punctBall) :
    puncInv Y∈bridgeOmega2Set := by
  have hF := closedBall7_flatTarget (by simpa [mem_closedBall,dist_zero_right] using hY.2.le)
  refine ⟨(flatBackward_rhoBound (by norm_num) hF).trans_lt (hY.2.trans (by norm_num)),?_⟩
  intro h
  have H := flat_right_inv (c:=1) (s:=0) (by norm_num) hF
  change puncFwd (puncInv Y)=Y at H
  rw [h,puncFwd_star] at H
  have hn := hY.1
  rw [←H,norm_zero] at hn
  exact (lt_irrefl _ hn)

private def cPunc : OpenPartialHomeomorph BridgeS Vec3 :=
  (bridgeChart₂.trans southFlat).trans (OpenPartialHomeomorph.ofSet punctBall punctBall_open)
private theorem puncRaw_target (Y : Vec3) (hY : Y∈punctBall) : Y∈(bridgeChart₂.trans southFlat).target :=
  ⟨closedBall7_flatTarget (by simpa [mem_closedBall,dist_zero_right] using hY.2.le),
    bridgeChart₂_target.symm ▸ puncInv_mem_omega2 hY⟩
private theorem cPunc_target : cPunc.target=punctBall := by
  ext Y
  exact ⟨fun h=>h.1,fun h=>⟨h,puncRaw_target Y h⟩⟩

private theorem cPunc_atlas : cPunc∈IsManifold.maximalAtlas I₃ ∞ BridgeS := by
  have hF : bridgeChart₂.trans southFlat∈IsManifold.maximalAtlas I₃ ∞ BridgeS :=
    chart_trans_atlas chart₂_atlas southFlat (fun _=>flatForward_smooth (by norm_num))
      (fun _ _=>(flatBackward_smooth 1 0).contDiffAt)
  exact chart_trans_atlas hF _ (fun _ _=>contDiff_id.contDiffAt) (fun _ _=>contDiff_id.contDiffAt)

private theorem cPunc_inverse {Y : Vec3} (hY : Y∈punctBall) :
    cPunc.symm Y=in₂ ⟨puncInv Y,puncInv_mem_omega2 hY⟩ := by
  change bridgeChart₂.symm (puncInv Y)=_
  exact bridgeChart₂_inverse (puncInv_mem_omega2 hY)

private theorem cPunc_not_north {p : BridgeS} (hp : p∈cPunc.source) : p∉range in₁ := by
  intro h
  let Y:=cPunc p
  have hY : Y∈punctBall := cPunc_target ▸ cPunc.map_source hp
  let y : Ω₂ := ⟨puncInv Y,puncInv_mem_omega2 hY⟩
  have hpY : p=in₂ y := (cPunc.left_inv hp).symm.trans (cPunc_inverse hY)
  obtain ⟨x,hx⟩:=h
  have he : in₁ x=in₂ y := hx.trans hpY
  have hG : x∈bridgeGlueHomeo.source ∧ bridgeGlueHomeo x=y :=
    (GlueSpace4.inl_eq_inr_iff bridgeGlueHomeo x y).mp he
  have hTG : y∈bridgeGlueHomeo.target := hG.2 ▸ bridgeGlueHomeo.map_source hG.1
  have hT : y.val∈rawGlueTarget := (bridgeGlue_target y).mp hTG
  have ht : 10<bridgeR (puncInv Y) := hT.1
  have hY7 : ‖Y‖<7 := hY.2
  have hF : Y∈flatTarget := closedBall7_flatTarget (by simpa [mem_closedBall,dist_zero_right] using hY7.le)
  have hB : bridgeR (puncInv Y)≤‖Y‖ := flatBackward_rhoBound (c:=1) (s:=0) (by norm_num) hF
  exact (not_lt_of_ge (hB.trans hY7.le)) (show 7<bridgeR (puncInv Y) from lt_trans (by norm_num) ht)

private theorem KCore_disj_punc : Disjoint KCore cPunc.source := by
  rw [Set.disjoint_left]
  rintro p ⟨u,hu,rfl⟩ hp
  have hu₁ : u∈bridgeOmega1Set := (show bridgeR u≤2 from hu).trans_lt (by linarith [wStar_range.1])
  apply cPunc_not_north hp
  exact ⟨⟨u,hu₁⟩,(bridgeChart₁_inverse hu₁).symm⟩

private def puncSmall (r : ℝ) : Set BridgeS :=
  cPunc.symm '' {Y:Vec3 | 0<‖Y‖ ∧ ‖Y‖<r}
private def puncClosed (r : ℝ) : Set BridgeS :=
  cPunc.symm '' {Y:Vec3 | 0<‖Y‖ ∧ ‖Y‖≤r}

private theorem puncSmall_north {r : ℝ} (hr : r<7) (x : Ω₁) : in₁ x∉puncSmall r := by
  rintro ⟨Y,hY,h⟩
  have hY' : Y∈punctBall := ⟨hY.1,hY.2.trans hr⟩
  have hs : in₁ x∈cPunc.source := h ▸ cPunc.map_target (cPunc_target.symm ▸ hY')
  exact cPunc_not_north hs (mem_range_self _)

private theorem puncInv_image_open {r : ℝ} (hr : r≤7) : IsOpen (puncInv '' Metric.ball 0 r) :=
  southFlat.symm.isOpen_image_of_subset_source isOpen_ball
    (fun Y hY=>closedBall7_flatTarget (by
      have ht : ‖Y‖<r := by simpa [mem_ball,dist_zero_right] using hY
      simpa [mem_closedBall,dist_zero_right] using ht.le.trans hr))

private theorem south_small_iff {r : ℝ} (_hr0 : 0<r) (hr : r<7) (x : Ω₂) :
    in₂ x∈puncSmall r ↔ x.val∈puncInv '' Metric.ball 0 r := by
  constructor
  · rintro ⟨Y,hY,he⟩
    have hY' : Y∈punctBall := ⟨hY.1,hY.2.trans hr⟩
    rw [cPunc_inverse hY'] at he
    exact ⟨Y,by simpa [mem_ball,dist_zero_right] using hY.2,
      congrArg Subtype.val ((GlueSpace4.inr_injective bridgeGlueHomeo) he)⟩
  · rintro ⟨Y,hY,he⟩
    have hn : ‖Y‖<r := by simpa [mem_ball,dist_zero_right] using hY
    have hn0 : 0<‖Y‖ := by
      by_contra! H
      have h0 : Y=0 := norm_eq_zero.mp (le_antisymm H (norm_nonneg _))
      rw [h0,puncInv_zero] at he
      exact x.property.2 he.symm
    have hY' : Y∈punctBall := ⟨hn0,hn.trans hr⟩
    refine ⟨Y,⟨hn0,hn⟩,?_⟩
    rw [cPunc_inverse hY']
    exact congrArg in₂ (Subtype.ext he)

private theorem compact_compl_small {r : ℝ} (hr0 : 0<r) (hr : r<7) :
    IsCompact (Set.univ\puncSmall r) := by
  let A : Set Vec3 := {u | bridgeR u≤bridgeWStar-15}
  let B : Set Vec3 := {u | bridgeR u≤16}\(puncInv '' Metric.ball 0 r)
  have hA : IsCompact A := tubeCompact (by linarith [wStar_range.1])
  have hSubA : A⊆bridgeChart₁.target := by
    intro u hu
    rw [bridgeChart₁_target]
    exact (show bridgeR u≤bridgeWStar-15 from hu).trans_lt (by linarith)
  have hB : IsCompact B := (tubeCompact (by norm_num : (0:ℝ)≤16)).diff (puncInv_image_open hr.le)
  have hSubB : B⊆bridgeChart₂.target := by
    intro u hu
    rw [bridgeChart₂_target]
    refine ⟨hu.1.trans_lt (by norm_num),?_⟩
    intro he; apply hu.2
    exact ⟨0,mem_ball_self hr0,puncInv_zero.trans he.symm⟩
  have hAc : IsCompact (bridgeChart₁.symm '' A) := hA.image_of_continuousOn
    (bridgeChart₁.continuousOn_invFun.mono hSubA)
  have hBc : IsCompact (bridgeChart₂.symm '' B) := hB.image_of_continuousOn
    (bridgeChart₂.continuousOn_invFun.mono hSubB)
  have heq : Set.univ\puncSmall r=(bridgeChart₁.symm '' A)∪(bridgeChart₂.symm '' B) := by
    ext p
    constructor
    · intro hp
      rcases ((GlueSpace4.range_inl_union_range_inr bridgeGlueHomeo).symm ▸ mem_univ p) with ⟨x,rfl⟩|⟨y,rfl⟩
      · by_cases hx : x.val∈A
        · exact Or.inl ⟨x.val,hx,bridgeChart₁_inverse x.property⟩
        · have hsrc : x∈bridgeGlueHomeo.source := (bridgeGlue_source x).mpr
            ⟨by change ¬ bridgeR x.val≤bridgeWStar-15 at hx; linarith [lt_of_not_ge hx],x.property⟩
          let y:=bridgeGlueHomeo x
          have he : in₁ x=in₂ y := (GlueSpace4.inl_eq_inr_iff _ _ _).mpr ⟨hsrc,rfl⟩
          have hR : bridgeR y.val=bridgeWStar-bridgeR x.val := by
            change bridgeR (bridgeGlueHomeo x).val=_
            rw [bridgeGlue_apply hsrc]
            exact (rawGlue_coordinates (source_conditions ((bridgeGlue_source _).mp hsrc)).1
              (source_conditions ((bridgeGlue_source _).mp hsrc)).2).2.2.1
          have hyB : y.val∈B := by
            refine ⟨?_,?_⟩
            · change bridgeR y.val≤16
              rw [hR]
              change ¬bridgeR x.val≤bridgeWStar-15 at hx
              linarith [lt_of_not_ge hx]
            · intro H; apply hp.2
              change in₁ x∈puncSmall r
              rw [he]
              exact (south_small_iff hr0 hr y).mpr H
          exact Or.inr ⟨y.val,hyB,(bridgeChart₂_inverse y.property).trans he.symm⟩
      · by_cases hy : bridgeR y.val≤16
        · have hyB : y.val∈B := ⟨hy,fun H=>hp.2 ((south_small_iff hr0 hr y).mpr H)⟩
          exact Or.inr ⟨y.val,hyB,bridgeChart₂_inverse y.property⟩
        · have hT : y∈bridgeGlueHomeo.target := (bridgeGlue_target y).mpr ⟨by linarith [lt_of_not_ge hy],y.property.1⟩
          let x:=bridgeGlueHomeo.symm y
          have hx := bridgeGlueHomeo.map_target hT
          have he : in₁ x=in₂ y := (GlueSpace4.inl_eq_inr_iff _ _ _).mpr ⟨hx,bridgeGlueHomeo.right_inv hT⟩
          have hR : bridgeR x.val=bridgeWStar-bridgeR y.val := by
            change bridgeR (bridgeGlueHomeo.symm y).val=_
            rw [bridgeGlue_inv hT]
            exact (rawGlue_coordinates (target_conditions ((bridgeGlue_target _).mp hT)).1
              (target_conditions ((bridgeGlue_target _).mp hT)).2).2.2.1
          have hxA : x.val∈A := by change bridgeR x.val≤_; rw [hR]; linarith [lt_of_not_ge hy]
          exact Or.inl ⟨x.val,hxA,(bridgeChart₁_inverse x.property).trans he⟩
    · rintro (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
      · have hu₁ : u∈bridgeOmega1Set := bridgeChart₁_target ▸ hSubA hu
        rw [bridgeChart₁_inverse hu₁]
        exact ⟨mem_univ _,puncSmall_north hr _⟩
      · have hu₂ : u∈bridgeOmega2Set := bridgeChart₂_target ▸ hSubB hu
        rw [bridgeChart₂_inverse hu₂]
        exact ⟨mem_univ _,fun h=>hu.2 ((south_small_iff hr0 hr _).mp h)⟩
  rw [heq]
  exact hAc.union hBc

private theorem closed_puncClosed {r : ℝ} (_hr0 : 0<r) (hr : r<7) : IsClosed (puncClosed r) := by
  have hSub : Metric.closedBall (0:Vec3) r⊆flatTarget := fun Y hY=>
    closedBall7_flatTarget (by
      have H : ‖Y‖≤r := by simpa [mem_closedBall,dist_zero_right] using hY
      simpa [mem_closedBall,dist_zero_right] using H.trans hr.le)
  have hC : IsClosed (puncInv '' Metric.closedBall (0:Vec3) r) :=
    ((isCompact_closedBall (0:Vec3) r).image (flatBackward_smooth 1 0).continuous).isClosed
  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
  rw [isClosed_sum_iff]
  constructor
  · have hE : Sum.inl ⁻¹' ((Quotient.mk (glueSetoid4 bridgeGlueHomeo)) ⁻¹' puncClosed r)=∅ := by
      ext x
      constructor
      · rintro ⟨Y,hY,he⟩
        have hY' : Y∈punctBall := ⟨hY.1,hY.2.trans_lt hr⟩
        have hp : in₁ x∈cPunc.source := by
          change cPunc.symm Y=in₁ x at he
          rw [←he]
          exact cPunc.map_target (cPunc_target.symm ▸ hY')
        exact (cPunc_not_north hp (mem_range_self _)).elim
      · exact False.elim
    change IsClosed (Sum.inl ⁻¹' ((Quotient.mk (glueSetoid4 bridgeGlueHomeo)) ⁻¹' puncClosed r))
    rw [hE]
    exact isClosed_empty
  · have hE : Sum.inr ⁻¹' ((Quotient.mk (glueSetoid4 bridgeGlueHomeo)) ⁻¹' puncClosed r)=
      Subtype.val ⁻¹' (puncInv '' Metric.closedBall (0:Vec3) r) := by
      ext y
      constructor
      · rintro ⟨Y,hY,he⟩
        have hY' : Y∈punctBall := ⟨hY.1,hY.2.trans_lt hr⟩
        rw [cPunc_inverse hY'] at he
        exact ⟨Y,by simpa [mem_closedBall,dist_zero_right] using hY.2,
          congrArg Subtype.val ((GlueSpace4.inr_injective bridgeGlueHomeo) he)⟩
      · rintro ⟨Y,hY,he⟩
        have hn : ‖Y‖≤r := by simpa [mem_closedBall,dist_zero_right] using hY
        have hn0 : 0<‖Y‖ := by
          by_contra! H
          have h0 : Y=0 := norm_eq_zero.mp (le_antisymm H (norm_nonneg _))
          rw [h0,puncInv_zero] at he
          exact y.property.2 he.symm
        have hY' : Y∈punctBall := ⟨hn0,hn.trans_lt hr⟩
        refine ⟨Y,⟨hn0,hn⟩,?_⟩
        rw [cPunc_inverse hY']
        exact congrArg in₂ (Subtype.ext he)
    change IsClosed (Sum.inr ⁻¹' ((Quotient.mk (glueSetoid4 bridgeGlueHomeo)) ⁻¹' puncClosed r))
    rw [hE]
    exact hC.preimage continuous_subtype_val

/-! ### 4. Genuine smooth vacuum metric and second fundamental form -/

open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
open ExteriorODE.NativeExteriorPatch
open scoped Matrix InnerProductSpace
local notation "Bilin" => (Vec3→L[ℝ] Vec3→L[ℝ] ℝ)

private theorem bridgeX_deriv {u : Vec3} (hu : 0<torusRhoSq3 u) :
    HasFDerivAt bridgeX (dX3 u) u := by
  unfold bridgeX
  exact (hasFDerivAt_torusRho3 hu).sub_const 5000
private theorem bridgeY_deriv (u : Vec3) : HasFDerivAt bridgeY dY3 u := (c3 2).hasFDerivAt

private def dRad (u : Vec3) : Vec3→L[ℝ] ℝ :=
  (bridgeX u/bridgeR u) • dX3 u+(bridgeY u/bridgeR u) • dY3
private def dAng (u : Vec3) : Vec3→L[ℝ] ℝ :=
  bridgeX u • dY3-bridgeY u • dX3 u

private theorem bridgeR_deriv {u : Vec3} (hu : 0<torusRhoSq3 u) (hr : 0<bridgeR u) :
    HasFDerivAt bridgeR (dRad u) u := by
  have H : HasFDerivAt bridgeRSq ((2*bridgeX u)•dX3 u+(2*bridgeY u)•dY3) u := by
    unfold bridgeRSq
    apply (((bridgeX_deriv hu).pow 2).add ((bridgeY_deriv u).pow 2)).congr_fderiv
    ext v; simp [pow_one]
  have hs : 0<bridgeRSq u := by rw [←bridgeR_sq]; exact sq_pos_of_pos hr
  have h := (Real.hasDerivAt_sqrt hs.ne').comp_hasFDerivAt u H
  apply h.congr_fderiv
  ext v
  change (1/(2*bridgeR u))*(2*bridgeX u*dX3 u v+2*bridgeY u*dY3 v)=dRad u v
  unfold dRad
  simp only [add_apply,_root_.smul_apply,smul_eq_mul]
  field_simp [hr.ne']

private theorem center_rotation {u : Vec3} (hu : 0<torusRho3 u) :
    let c:=u 0/torusRho3 u
    let s:=u 1/torusRho3 u
    c^2+s^2=1 ∧ rotXi c s u=torusRho3 u := by
  dsimp only
  have hs:=rho_sq u
  unfold torusRhoSq3 at hs
  constructor
  · field_simp [hu.ne']
    linarith
  · unfold rotXi
    field_simp [hu.ne']
    linarith

private theorem tubeMove_rotXi (u : Vec3) (x y c s : ℝ) :
    rotXi c s (tubeMove u x y)=((5000+x)/torusRho3 u)*rotXi c s u := by
  unfold rotXi
  rw [tubeMove_zero,tubeMove_one]
  ring
private theorem tubeMove_rotEta (u : Vec3) (x y c s : ℝ) :
    rotEta c s (tubeMove u x y)=((5000+x)/torusRho3 u)*rotEta c s u := by
  unfold rotEta
  rw [tubeMove_zero,tubeMove_one]
  ring
private theorem tubeMove_rotPhi {u : Vec3} {x y c s : ℝ} (hu : 0<torusRho3 u) (hx : 0<5000+x) :
    rotPhi c s (tubeMove u x y)=rotPhi c s u := by
  unfold rotPhi
  rw [tubeMove_rotEta,tubeMove_rotXi,mul_div_mul_left _ _ (div_pos hx hu).ne']

private theorem tubeMove_differentials {f g : Vec3→ℝ} {u : Vec3}
    (hu : 0<torusRhoSq3 u) (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g u)
    (hx : 0<5000+f u) (v : Vec3) :
    let F:=fun X=>tubeMove X (f X) (g X)
    let L:=fderiv ℝ F u
    dX3 (F u) (L v)=fderiv ℝ f u v ∧
    dY3 (L v)=fderiv ℝ g u v ∧
    dZ3 (F u) (L v)=dZ3 u v := by
  let F:=fun X=>tubeMove X (f X) (g X)
  let L:=fderiv ℝ F u
  have hF : HasFDerivAt F L u := ((tubeMove_smoothAt hu hf hg).differentiableAt (by simp)).hasFDerivAt
  have hρ : 0<torusRho3 u := Real.sqrt_pos.mpr hu
  have hρF : torusRho3 (F u)=5000+f u := tubeMove_rho hρ hx
  have hρFs : 0<torusRhoSq3 (F u) := by rw [←rho_sq,hρF]; exact sq_pos_of_pos hx
  have evρ : ∀ᶠ z in 𝓝 u, 0<torusRho3 z := rho_continuous.continuousAt.eventually (lt_mem_nhds hρ)
  have evf : ∀ᶠ z in 𝓝 u, 0<5000+f z :=
    (continuousAt_const.add hf.continuousAt).eventually (lt_mem_nhds hx)
  have eX : (bridgeX∘F)=ᶠ[𝓝 u]f := by
    filter_upwards [evρ,evf] with z hz hz'
    exact tubeMove_x hz hz'
  have eY : (bridgeY∘F)=ᶠ[𝓝 u]g := Filter.Eventually.of_forall (fun z=>tubeMove_y z (f z) (g z))
  have hDX := ((bridgeX_deriv hρFs).comp u hF).fderiv.symm.trans eX.fderiv_eq
  have hDY := ((bridgeY_deriv (F u)).comp u hF).fderiv.symm.trans eY.fderiv_eq
  let c:=u 0/torusRho3 u
  let s:=u 1/torusRho3 u
  have hcs : c^2+s^2=1 := (center_rotation hρ).1
  have hxi : rotXi c s u=torusRho3 u := (center_rotation hρ).2
  have hxi0 : 0<rotXi c s u := hxi.symm ▸ hρ
  have hxF : 0<rotXi c s (F u) := by
    change 0<rotXi c s (tubeMove u (f u) (g u))
    rw [tubeMove_rotXi,hxi]
    exact mul_pos (div_pos hx hρ) hρ
  have eZ : (rotPhi c s∘F)=ᶠ[𝓝 u](rotPhi c s) := by
    filter_upwards [evρ,evf] with z hz hz'
    exact tubeMove_rotPhi hz hz'
  have hDZ := ((hasFDerivAt_rotPhi hcs hxF).comp u hF).fderiv.symm.trans
    (eZ.fderiv_eq.trans (hasFDerivAt_rotPhi hcs hxi0).fderiv)
  refine ⟨DFunLike.congr_fun hDX v,DFunLike.congr_fun hDY v,?_⟩
  have h:=DFunLike.congr_fun hDZ v
  change (1/5:ℝ)*dZ3 (F u) (L v)=(1/5:ℝ)*dZ3 u v at h
  linarith only [h]

private theorem north_differentials {u : Vec3} (hu : u∈northSource) (v : Vec3) :
    let L:=fderiv ℝ northForward u
    dX3 (northForward u) (L v)=dX3 u v ∧ dY3 (L v)=dY3 v ∧
      dZ3 (northForward u) (L v)=dZ3 u v := by
  have hρ:=rhoSq_pos_of_tube ((northSource_radius hu).trans (by norm_num))
  have hx : 0<5000+(bridgeX u-4990) := by linarith [neg_abs_le (bridgeX u),minorX_le_radius u,northSource_radius hu]
  have H := tubeMove_differentials hρ ((bridgeX_smoothAt hρ).sub (contDiffAt_const (c:=(4990:ℝ))))
    (show ContDiffAt ℝ ∞ bridgeY u from (c3 2).contDiff.contDiffAt) hx v
  dsimp only at H
  rw [((bridgeX_deriv hρ).sub_const 4990).fderiv,(bridgeY_deriv u).fderiv] at H
  exact H

private def glueFactor (u : Vec3) : ℝ := (bridgeWStar-bridgeR u)/bridgeR u
private theorem glueFactor_deriv {u : Vec3} (hu : 0<torusRhoSq3 u) (hr : 0<bridgeR u) :
    HasFDerivAt glueFactor ((-bridgeWStar/(bridgeR u)^2)•dRad u) u := by
  unfold glueFactor
  have hI := (hasDerivAt_inv hr.ne').comp_hasFDerivAt u (bridgeR_deriv hu hr)
  have H:=((hasFDerivAt_const bridgeWStar u).sub (bridgeR_deriv hu hr)).mul hI
  change HasFDerivAt (fun X=>(bridgeWStar-bridgeR X)*(bridgeR X)⁻¹) _ u at H
  rw [show (fun X=>(bridgeWStar-bridgeR X)*(bridgeR X)⁻¹)=(fun X=>(bridgeWStar-bridgeR X)/bridgeR X) from by funext; rw [div_eq_mul_inv]] at H
  apply H.congr_fderiv
  ext v
  simp only [add_apply,sub_apply,zero_apply,_root_.smul_apply,smul_eq_mul,Pi.sub_apply,Function.comp_apply]
  field_simp [hr.ne']
  ring

private theorem rawGlue_differentials {u : Vec3} (hu0 : 0<bridgeR u) (huW : bridgeR u<bridgeWStar) (v : Vec3) :
    let a:=glueFactor u
    let L:=fderiv ℝ rawGlueFwd u
    let z:=-bridgeWStar/(bridgeR u)^2*dRad u v
    dX3 (rawGlueFwd u) (L v)=z*bridgeX u+a*dX3 u v ∧
      dY3 (L v)=z*bridgeY u+a*dY3 v ∧
      dZ3 (rawGlueFwd u) (L v)=dZ3 u v := by
  have hu:=rhoSq_pos_of_tube (huW.trans (wStar_range.2.trans (by norm_num)))
  have ha : ContDiffAt ℝ ∞ glueFactor u :=
    (contDiffAt_const.sub (bridgeR_smoothAt hu hu0)).div (bridgeR_smoothAt hu hu0) hu0.ne'
  have hapos : 0<glueFactor u := div_pos (sub_pos.mpr huW) hu0
  have hx : 0<5000+glueFactor u*bridgeX u := by
    have H:=mul_le_mul_of_nonneg_left ((neg_abs_le (bridgeX u)).trans' (neg_le_neg (minorX_le_radius u))) hapos.le
    have H' : glueFactor u*bridgeR u=bridgeWStar-bridgeR u := div_mul_cancel₀ _ hu0.ne'
    rw [mul_neg,H'] at H
    linarith [wStar_range.2]
  have H := tubeMove_differentials hu (ha.mul (bridgeX_smoothAt hu))
    (ha.mul (show ContDiffAt ℝ ∞ bridgeY u from (c3 2).contDiff.contDiffAt)) hx v
  dsimp only at H
  rw [show (fun x=>glueFactor x*bridgeX x)=glueFactor*bridgeX from rfl,
    show (fun x=>glueFactor x*bridgeY x)=glueFactor*bridgeY from rfl,
    ((glueFactor_deriv hu hu0).mul (bridgeX_deriv hu)).fderiv,
    ((glueFactor_deriv hu hu0).mul (bridgeY_deriv u)).fderiv] at H
  simp only [add_apply,_root_.smul_apply,smul_eq_mul] at H
  change dX3 (rawGlueFwd u) (fderiv ℝ rawGlueFwd u v)=_ ∧
    dY3 (fderiv ℝ rawGlueFwd u v)=_ ∧ dZ3 (rawGlueFwd u) (fderiv ℝ rawGlueFwd u v)=dZ3 u v
  refine ⟨?_,?_,H.2.2⟩
  · rw [show dX3 (rawGlueFwd u) (fderiv ℝ rawGlueFwd u v)=_ from H.1]
    ring
  · rw [show dY3 (fderiv ℝ rawGlueFwd u v)=_ from H.2.1]
    ring


private def clampedR (W : ℝ) : ℝ := Real.sqrt (bridgeClampPos 10000 W)
private def warpCorrection (W : ℝ) : ℝ :=
  ((bridgeB (clampedR W))^2-bridgeClampPos 10000 W)/(bridgeClampPos 10000 W)^2
private def warpRate (W : ℝ) : ℝ := bridgeS (clampedR W)

private theorem clamp_pos (W : ℝ) : 0<bridgeClampPos 10000 W :=
  lt_of_lt_of_le (by norm_num) (le_bridgeClampPos (by norm_num) _)
private theorem clamp_small {W : ℝ} (hW : W≤1000000) : bridgeClampPos 10000 W≤1000000 := by
  rcases le_or_gt W 10000 with h|h
  · rw [bridgeClampPos_eq_of_le (by norm_num) h]; norm_num
  · unfold bridgeClampPos
    have H:=mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one ((W-10000)/10000)) (sub_nonneg.mpr h.le)
    linarith
private theorem clamp_smooth : ContDiff ℝ ∞ clampedR := by
  rw [contDiff_iff_contDiffAt]
  intro W
  exact contDiffAt_sqrt_of_pos (contDiff_bridgeClampPos 10000).contDiffAt (clamp_pos W)
private theorem warpCorrection_smooth : ContDiff ℝ ∞ warpCorrection := by
  unfold warpCorrection
  exact (((contDiff_bridgeB.comp clamp_smooth).pow 2).sub (contDiff_bridgeClampPos 10000)).div
    ((contDiff_bridgeClampPos 10000).pow 2) (fun W=>pow_ne_zero _ (clamp_pos W).ne')
private theorem warpRate_smooth : ContDiff ℝ ∞ warpRate := contDiff_bridgeS.comp clamp_smooth

private theorem warp_small {W : ℝ} (hW : W≤1000000) :
    warpCorrection W=0 ∧ warpRate W=0 := by
  have hr : clampedR W≤1000 := by
    unfold clampedR
    calc _≤Real.sqrt 1000000 := Real.sqrt_le_sqrt (clamp_small hW)
         _=_ := by norm_num
  unfold warpCorrection warpRate
  rw [bridgeB_eq_left hr,bridgeS,bridgeSFn_eq_zero_of_le _ hr]
  have H : (clampedR W)^2=bridgeClampPos 10000 W := Real.sq_sqrt (clamp_pos W).le
  rw [H,sub_self,zero_div]
  exact ⟨rfl,rfl⟩

private theorem warp_at_radius {u : Vec3} (hr : 0<bridgeR u) :
    warpCorrection (bridgeRSq u)=((bridgeB (bridgeR u))^2-(bridgeR u)^2)/(bridgeR u)^4 ∧
    warpRate (bridgeRSq u)=bridgeS (bridgeR u) := by
  by_cases H : bridgeRSq u≥20000
  · unfold warpCorrection warpRate clampedR
    rw [bridgeClampPos_eq_self (by norm_num) (by linarith)]
    change ((bridgeB (bridgeR u))^2-bridgeRSq u)/(bridgeRSq u)^2=_ ∧ _
    rw [←bridgeR_sq]
    constructor
    · ring
    · rw [Real.sqrt_sq hr.le]
  · have hw : bridgeRSq u≤1000000 := by linarith [lt_of_not_ge H]
    have hr' : bridgeR u≤1000 := by rw [←bridgeR_sq] at hw; nlinarith
    rw [(warp_small hw).1,(warp_small hw).2,bridgeB_eq_left hr',bridgeS,bridgeSFn_eq_zero_of_le _ hr']
    simp

private def sqForm (L : Vec3→L[ℝ] ℝ) : Bilin := L.smulRight L
private def gMinor (u : Vec3) : Bilin := sqForm (dX3 u)+sqForm dY3
private def gPerp (u : Vec3) : Bilin := gMinor u+warpCorrection (bridgeRSq u)•sqForm (dAng u)
private def gNorth (u : Vec3) : Bilin := gPerp u+sqForm (dZ3 u)
private def kNorth (u : Vec3) : Bilin :=
  warpRate (bridgeRSq u)•gPerp u+(1-warpRate (bridgeRSq u))•sqForm (dZ3 u)
private def gSouth (u : Vec3) : Bilin := gMinor u+sqForm (dZ3 u)
private def kSouth (u : Vec3) : Bilin := (2:ℝ)•gMinor u-sqForm (dZ3 u)

private theorem sqForm_apply (L : Vec3→L[ℝ] ℝ) (v w : Vec3) :
    sqForm L v w=L v*L w := by simp [sqForm,ContinuousLinearMap.smulRight_apply]

private theorem gNorth_apply (u v w : Vec3) : gNorth u v w=
    dX3 u v*dX3 u w+dY3 v*dY3 w+warpCorrection (bridgeRSq u)*dAng u v*dAng u w+
    dZ3 u v*dZ3 u w := by
  simp only [gNorth,gPerp,gMinor,add_apply,_root_.smul_apply,smul_eq_mul,sqForm_apply]
  ring
private theorem kNorth_apply (u v w : Vec3) : kNorth u v w=
    warpRate (bridgeRSq u)*(dX3 u v*dX3 u w+dY3 v*dY3 w+
      warpCorrection (bridgeRSq u)*dAng u v*dAng u w)+(1-warpRate (bridgeRSq u))*dZ3 u v*dZ3 u w := by
  simp only [kNorth,gPerp,gMinor,add_apply,_root_.smul_apply,smul_eq_mul,sqForm_apply]
  ring
private theorem gSouth_apply (u v w : Vec3) : gSouth u v w=
    dX3 u v*dX3 u w+dY3 v*dY3 w+dZ3 u v*dZ3 u w := by
  simp [gSouth,gMinor,sqForm_apply,add_apply]
private theorem kSouth_apply (u v w : Vec3) : kSouth u v w=
    2*(dX3 u v*dX3 u w+dY3 v*dY3 w)-dZ3 u v*dZ3 u w := by
  simp only [kSouth,gMinor,sub_apply,add_apply,_root_.smul_apply,smul_eq_mul,sqForm_apply]

private theorem generic_smooth_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec3→ℝ} {g : Vec3→V} {u : Vec3}
    (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g u) :
    ContDiffAt ℝ ∞ (fun X=>f X•g X) u := hf.smul hg

private theorem dx_smooth {u : Vec3} (hu : 0<torusRhoSq3 u) : ContDiffAt ℝ ∞ dX3 u := by
  have hρ : torusRho3 u≠0 := (Real.sqrt_pos.mpr hu).ne'
  have h0 := (c3 0).contDiff.contDiffAt.div (rho_smoothAt hu) hρ
  have h1 := (c3 1).contDiff.contDiffAt.div (rho_smoothAt hu) hρ
  unfold dX3
  exact (generic_smooth_smul h0 contDiffAt_const).add (generic_smooth_smul h1 contDiffAt_const)
private theorem dz_smooth {u : Vec3} (hu : 0<torusRhoSq3 u) : ContDiffAt ℝ ∞ dZ3 u := by
  have hSq : ContDiff ℝ ∞ torusRhoSq3 := ((c3 0).contDiff.pow 2).add ((c3 1).contDiff.pow 2)
  unfold dZ3
  exact (generic_smooth_smul ((contDiffAt_const.mul (c3 1).contDiff.contDiffAt).div hSq.contDiffAt hu.ne') contDiffAt_const).add
    (generic_smooth_smul ((contDiffAt_const.mul (c3 0).contDiff.contDiffAt).div hSq.contDiffAt hu.ne') contDiffAt_const)
private theorem dang_smooth {u : Vec3} (hu : 0<torusRhoSq3 u) : ContDiffAt ℝ ∞ dAng u :=
  (generic_smooth_smul (bridgeX_smoothAt hu) contDiffAt_const).sub
    (generic_smooth_smul (c3 2).contDiff.contDiffAt (dx_smooth hu))

private theorem sqForm_smooth {f : Vec3→Vec3→L[ℝ] ℝ} {u : Vec3} (hf : ContDiffAt ℝ ∞ f u) :
    ContDiffAt ℝ ∞ (fun X=>sqForm (f X)) u :=
  hf.smulRight hf

private theorem gMinor_smooth {u : Vec3} (hu : 0<torusRhoSq3 u) : ContDiffAt ℝ ∞ gMinor u :=
  (sqForm_smooth (dx_smooth hu)).add contDiffAt_const
private theorem gPerp_smooth {u : Vec3} (hu : 0<torusRhoSq3 u) : ContDiffAt ℝ ∞ gPerp u :=
  (gMinor_smooth hu).add (generic_smooth_smul (warpCorrection_smooth.contDiffAt.comp u (bridgeRSq_smoothAt hu)) (sqForm_smooth (dang_smooth hu)))
private theorem gNorth_smooth {u : Vec3} (hu : 0<torusRhoSq3 u) : ContDiffAt ℝ ∞ gNorth u :=
  (gPerp_smooth hu).add (sqForm_smooth (dz_smooth hu))
private theorem kNorth_smooth {u : Vec3} (hu : 0<torusRhoSq3 u) : ContDiffAt ℝ ∞ kNorth u := by
  have h := warpRate_smooth.contDiffAt.comp u (bridgeRSq_smoothAt hu)
  exact (generic_smooth_smul h (gPerp_smooth hu)).add
    (generic_smooth_smul (contDiffAt_const.sub h) (sqForm_smooth (dz_smooth hu)))
private theorem gSouth_smooth {u : Vec3} (hu : 0<torusRhoSq3 u) : ContDiffAt ℝ ∞ gSouth u :=
  (gMinor_smooth hu).add (sqForm_smooth (dz_smooth hu))
private theorem kSouth_smooth {u : Vec3} (hu : 0<torusRhoSq3 u) : ContDiffAt ℝ ∞ kSouth u :=
  (generic_smooth_smul (contDiffAt_const (c:=(2:ℝ))) (gMinor_smooth hu)).sub (sqForm_smooth (dz_smooth hu))

private theorem minor_polar_identity {u : Vec3} (hr : 0<bridgeR u) (v w : Vec3) :
    dX3 u v*dX3 u w+dY3 v*dY3 w =
      dRad u v*dRad u w+dAng u v*dAng u w/(bridgeR u)^2 := by
  have H : (bridgeR u)^2=(bridgeX u)^2+(bridgeY u)^2 := bridgeR_sq u
  unfold dRad dAng
  simp only [add_apply,sub_apply,_root_.smul_apply,smul_eq_mul]
  field_simp [hr.ne']
  linear_combination (dX3 u v*dX3 u w+dY3 v*dY3 w)*H

private theorem gNorth_polar {u : Vec3} (hr : 0<bridgeR u) (v w : Vec3) :
    gNorth u v w=dRad u v*dRad u w+
      ((bridgeB (bridgeR u))/(bridgeR u)^2)^2*dAng u v*dAng u w+dZ3 u v*dZ3 u w := by
  rw [gNorth_apply,(warp_at_radius hr).1,minor_polar_identity hr]
  field_simp [hr.ne']
  ring
private theorem kNorth_polar {u : Vec3} (hr : 0<bridgeR u) (v w : Vec3) :
    kNorth u v w=bridgeS (bridgeR u)*(dRad u v*dRad u w+
      ((bridgeB (bridgeR u))/(bridgeR u)^2)^2*dAng u v*dAng u w)+(1-bridgeS (bridgeR u))*dZ3 u v*dZ3 u w := by
  rw [kNorth_apply,(warp_at_radius hr).1,(warp_at_radius hr).2,minor_polar_identity hr]
  field_simp [hr.ne']
  ring

private theorem gNorth_small {u : Vec3} (hr : bridgeR u≤1000) (v w : Vec3) :
    gNorth u v w=gSouth u v w ∧ kNorth u v w=dZ3 u v*dZ3 u w := by
  have H : bridgeRSq u≤1000000 := by rw [←bridgeR_sq]; nlinarith [bridgeR_nonneg u]
  rw [gNorth_apply,gSouth_apply,kNorth_apply,(warp_small H).1,(warp_small H).2]
  simp

private theorem rawGlue_polar_derivatives {u : Vec3} (hu0 : 0<bridgeR u) (huW : bridgeR u<bridgeWStar)
    (v : Vec3) :
    let L:=fderiv ℝ rawGlueFwd u
    dRad (rawGlueFwd u) (L v)= -dRad u v ∧
    dAng (rawGlueFwd u) (L v)=(glueFactor u)^2*dAng u v ∧
    dZ3 (rawGlueFwd u) (L v)=dZ3 u v := by
  let L:=fderiv ℝ rawGlueFwd u
  let a:=glueFactor u
  let r:=bridgeR u
  obtain ⟨hX,hY,hR,_⟩:=rawGlue_coordinates hu0 huW
  obtain ⟨hdX,hdY,hdZ⟩:=rawGlue_differentials hu0 huW v
  have hX' : bridgeX (rawGlueFwd u)=a*bridgeX u := hX
  have hY' : bridgeY (rawGlueFwd u)=a*bridgeY u := hY
  have hR' : bridgeR (rawGlueFwd u)=bridgeWStar-r := hR
  change dX3 (rawGlueFwd u) (L v)=(-bridgeWStar/r^2*dRad u v)*bridgeX u+a*dX3 u v at hdX
  change dY3 (L v)=(-bridgeWStar/r^2*dRad u v)*bridgeY u+a*dY3 v at hdY
  refine ⟨?_,?_,hdZ⟩
  · change dRad (rawGlueFwd u) (L v)= -dRad u v
    unfold dRad at ⊢ hdX hdY
    simp only [add_apply,_root_.smul_apply,smul_eq_mul] at ⊢ hdX hdY
    rw [hX',hY',hR',hdX,hdY]
    have hr : r≠0 := hu0.ne'
    have hs : bridgeWStar-r≠0 := (sub_pos.mpr huW).ne'
    have he : (a*bridgeX u)/(bridgeWStar-r)=bridgeX u/r := by dsimp [a,glueFactor,r]; field_simp [hu0.ne',(sub_pos.mpr huW).ne']
    have he' : (a*bridgeY u)/(bridgeWStar-r)=bridgeY u/r := by dsimp [a,glueFactor,r]; field_simp [hu0.ne',(sub_pos.mpr huW).ne']
    rw [he,he']
    let X:=bridgeX u
    let Y:=bridgeY u
    let U:=dX3 u v
    let V:=dY3 v
    let D:=X/r*U+Y/r*V
    have H : X^2+Y^2=r^2 := (bridgeR_sq u).symm
    change X/r*((-bridgeWStar/r^2*D)*X+a*U)+Y/r*((-bridgeWStar/r^2*D)*Y+a*V)= -D
    calc
      _=(-bridgeWStar/r^2*D)*(X^2+Y^2)/r+a*D := by dsimp [D]; ring
      _=(-bridgeWStar/r^2*D)*r^2/r+a*D := by rw [H]
      _= -D := by
        have ha : a=(bridgeWStar-r)/r := rfl
        rw [ha]
        field_simp [hr]
        ring
  · change dAng (rawGlueFwd u) (L v)=a^2*dAng u v
    unfold dAng
    simp only [sub_apply,_root_.smul_apply,smul_eq_mul]
    rw [hX',hY',hdX,hdY]
    ring

private theorem rawGlue_metric_overlap {u : Vec3} (hu : u∈rawGlueSource) (v w : Vec3) :
    let L:=fderiv ℝ rawGlueFwd u
    gSouth (rawGlueFwd u) (L v) (L w)=gNorth u v w ∧
    kSouth (rawGlueFwd u) (L v) (L w)=kNorth u v w := by
  obtain ⟨hu0,huW⟩:=source_conditions hu
  let L:=fderiv ℝ rawGlueFwd u
  let a:=glueFactor u
  let r:=bridgeR u
  let r':=bridgeWStar-r
  have hr : 0<r := hu0
  have hr' : 0<r' := sub_pos.mpr huW
  have hR : bridgeR (rawGlueFwd u)=r' := (rawGlue_coordinates hu0 huW).2.2.1
  have hv:=rawGlue_polar_derivatives hu0 huW v
  have hw:=rawGlue_polar_derivatives hu0 huW w
  change _ ∧ _ at hv hw
  have hB : bridgeB r=r' := bridgeB_eq_right (by linarith [hu.1,wStar_range.1])
  have hS : bridgeS r=2 := bridgeSFn_eq_two_of_ge _ (by linarith [hu.1,wStar_range.1])
  have hCoeff : a^2*a^2/r'^2=(r'/r^2)^2 := by
    change ((r'/r)^2)*((r'/r)^2)/r'^2=(r'/r^2)^2
    field_simp [hr.ne',hr'.ne']
  change gSouth (rawGlueFwd u) (L v) (L w)=gNorth u v w ∧
    kSouth (rawGlueFwd u) (L v) (L w)=kNorth u v w
  constructor
  · rw [gSouth_apply,minor_polar_identity (hR.symm ▸ hr'),gNorth_polar hu0,hv.1,hw.1,
      hv.2.1,hw.2.1,hv.2.2,hw.2.2,hR]
    change _=dRad u v*dRad u w+(bridgeB r/r^2)^2*dAng u v*dAng u w+dZ3 u v*dZ3 u w
    rw [hB,←hCoeff]
    ring
  · rw [kSouth_apply,minor_polar_identity (hR.symm ▸ hr'),kNorth_polar hu0,hv.1,hw.1,
      hv.2.1,hw.2.1,hv.2.2,hw.2.2,hR]
    change _=bridgeS r*(dRad u v*dRad u w+(bridgeB r/r^2)^2*dAng u v*dAng u w)+(1-bridgeS r)*dZ3 u v*dZ3 u w
    rw [hB,hS,←hCoeff]
    ring

private theorem gSouth_positive {u : Vec3} (hu : 0<torusRhoSq3 u) {v : Vec3} (hv : v≠0) :
    0<gSouth u v v := by
  rw [gSouth_apply]
  by_contra! h
  have hz : dX3 u v=0 ∧ dY3 v=0 ∧ dZ3 u v=0 := by
    constructor
    · nlinarith [sq_nonneg (dY3 v),sq_nonneg (dZ3 u v)]
    · constructor <;> nlinarith [sq_nonneg (dX3 u v),sq_nonneg (dY3 v),sq_nonneg (dZ3 u v)]
  have H:=dX3_sq_add_dY3_sq_add_scaled_dZ3_sq hu v
  rw [hz.1,hz.2.1,hz.2.2] at H
  apply hv
  apply norm_eq_zero.mp
  nlinarith [vec3_norm_sq v,norm_nonneg v]

private theorem gNorth_positive {u : Vec3} (hu : u∈bridgeOmega1Set) {v : Vec3} (hv : v≠0) :
    0<gNorth u v v := by
  have huρ := rhoSq_pos_of_tube ((show bridgeR u<bridgeWStar-10 from hu).trans (by linarith [wStar_range.2]))
  by_cases hr : bridgeR u=0
  · rw [(gNorth_small (by rw [hr]; norm_num) v v).1]
    exact gSouth_positive huρ hv
  · have hr0 := lt_of_le_of_ne (bridgeR_nonneg u) (Ne.symm (show bridgeR u≠0 from hr))
    have hrW : bridgeR u<bridgeWStar := (show bridgeR u<bridgeWStar-10 from hu).trans (by linarith)
    have hB:=bridgeB_pos hr0 hrW
    rw [gNorth_polar hr0]
    let b:=bridgeB (bridgeR u)/(bridgeR u)^2
    have hb : 0<b := div_pos hB (sq_pos_of_pos hr0)
    change 0<dRad u v*dRad u v+b^2*dAng u v*dAng u v+dZ3 u v*dZ3 u v
    by_contra! h
    have h' : dRad u v^2+(b*dAng u v)^2+dZ3 u v^2≤0 := by nlinarith only [h]
    have hRad : dRad u v=0 := by nlinarith [sq_nonneg (b*dAng u v),sq_nonneg (dZ3 u v)]
    have hAng' : b*dAng u v=0 := by nlinarith [sq_nonneg (dRad u v),sq_nonneg (dZ3 u v)]
    have hAng : dAng u v=0 := (mul_eq_zero.mp hAng').resolve_left hb.ne'
    have hZ : dZ3 u v=0 := by nlinarith [sq_nonneg (dRad u v),sq_nonneg (b*dAng u v)]
    have H:=minor_polar_identity hr0 v v
    rw [hRad,hAng] at H
    simp only [mul_zero,zero_div,add_zero] at H
    have hX : dX3 u v=0 := by nlinarith [sq_nonneg (dY3 v)]
    have hY : dY3 v=0 := by nlinarith [sq_nonneg (dX3 u v)]
    have he:=dX3_sq_add_dY3_sq_add_scaled_dZ3_sq huρ v
    rw [hX,hY,hZ] at he
    apply hv
    apply norm_eq_zero.mp
    nlinarith [vec3_norm_sq v,norm_nonneg v]

private theorem allCharts (p : BridgeS) : p∈bridgeChart₁.source ∨ p∈bridgeChart₂.source := by
  rw [bridgeChart₁_source,bridgeChart₂_source]
  have h : p∈range in₁∪range in₂ := (GlueSpace4.range_inl_union_range_inr bridgeGlueHomeo).symm ▸ mem_univ p
  exact h

private theorem chartTransition_value {p : BridgeS} (h₁ : p∈bridgeChart₁.source) (h₂ : p∈bridgeChart₂.source) :
    bridgeChart₁ p∈rawGlueSource ∧ bridgeChart₂ p=rawGlueFwd (bridgeChart₁ p) := by
  have hx : bridgeChart₁ p∈(bridgeChart₁.symm.trans bridgeChart₂).source :=
    ⟨bridgeChart₁.map_source h₁, by change bridgeChart₁.symm (bridgeChart₁ p)∈bridgeChart₂.source; rw [bridgeChart₁.left_inv h₁]; exact h₂⟩
  have hr : bridgeChart₁ p∈rawGlueSource := transition_source ▸ hx
  have he := transition_eq.2 hx
  change bridgeChart₂ (bridgeChart₁.symm (bridgeChart₁ p))=rawGlueFwd (bridgeChart₁ p) at he
  rw [bridgeChart₁.left_inv h₁] at he
  exact ⟨hr,he⟩

private theorem chartTransition_deriv {p : BridgeS} (h₁ : p∈bridgeChart₁.source) (h₂ : p∈bridgeChart₂.source)
    (v : TangentSpace I₃ p) :
    mfderiv I₃ I₃ bridgeChart₂ p v =
      fderiv ℝ rawGlueFwd (bridgeChart₁ p) (mfderiv I₃ I₃ bridgeChart₁ p v) := by
  have he : (bridgeChart₂:BridgeS→Vec3)=ᶠ[𝓝 p] rawGlueFwd∘bridgeChart₁ := by
    filter_upwards [(bridgeChart₁.open_source.inter bridgeChart₂.open_source).mem_nhds ⟨h₁,h₂⟩] with q hq
    exact (chartTransition_value hq.1 hq.2).2
  have hS := (chartTransition_value h₁ h₂).1
  have hmd₁ := (contMDiffAt_of_mem_maximalAtlas chart₁_atlas h₁).mdifferentiableAt (by simp)
  have hmd₂ := (rawGlue_smoothAt (source_conditions hS).1 (source_conditions hS).2).contMDiffAt.mdifferentiableAt (by simp)
  have H : @Eq (TangentSpace I₃ p→L[ℝ] Vec3) (mfderiv I₃ I₃ bridgeChart₂ p)
      (mfderiv I₃ I₃ (rawGlueFwd∘bridgeChart₁) p) := he.mfderiv_eq
  have hcomp : @Eq (TangentSpace I₃ p→L[ℝ] Vec3) (mfderiv I₃ I₃ (rawGlueFwd∘bridgeChart₁) p)
      ((mfderiv I₃ I₃ rawGlueFwd (bridgeChart₁ p)).comp (mfderiv I₃ I₃ bridgeChart₁ p)) :=
    mfderiv_comp p hmd₂ hmd₁
  have h := DFunLike.congr_fun (H.trans hcomp) v
  change _=mfderiv I₃ I₃ rawGlueFwd (bridgeChart₁ p) (mfderiv I₃ I₃ bridgeChart₁ p v) at h
  rw [mfderiv_eq_fderiv] at h
  exact h


private theorem forms_overlap {p : BridgeS} (h₁ : p∈bridgeChart₁.source) (h₂ : p∈bridgeChart₂.source) :
    chartPull bridgeChart₁ gNorth p=chartPull bridgeChart₂ gSouth p ∧
    chartPull bridgeChart₁ kNorth p=chartPull bridgeChart₂ kSouth p := by
  have hT := chartTransition_value h₁ h₂
  constructor
  · ext v w
    change gNorth (bridgeChart₁ p) (mfderiv I₃ I₃ bridgeChart₁ p v) (mfderiv I₃ I₃ bridgeChart₁ p w)=
      gSouth (bridgeChart₂ p) (mfderiv I₃ I₃ bridgeChart₂ p v) (mfderiv I₃ I₃ bridgeChart₂ p w)
    rw [chartTransition_deriv h₁ h₂ v,chartTransition_deriv h₁ h₂ w,hT.2]
    exact (rawGlue_metric_overlap hT.1 _ _).1.symm
  · ext v w
    change kNorth (bridgeChart₁ p) (mfderiv I₃ I₃ bridgeChart₁ p v) (mfderiv I₃ I₃ bridgeChart₁ p w)=
      kSouth (bridgeChart₂ p) (mfderiv I₃ I₃ bridgeChart₂ p v) (mfderiv I₃ I₃ bridgeChart₂ p w)
    rw [chartTransition_deriv h₁ h₂ v,chartTransition_deriv h₁ h₂ w,hT.2]
    exact (rawGlue_metric_overlap hT.1 _ _).2.symm

private def gluedForm (G₁ G₂ : Vec3→Bilin) (p : BridgeS) :
    TangentSpace I₃ p→L[ℝ] TangentSpace I₃ p→L[ℝ] ℝ := by
  classical
  exact if p∈bridgeChart₁.source then chartPull bridgeChart₁ G₁ p else chartPull bridgeChart₂ G₂ p

private theorem gluedForm_left (G₁ G₂ : Vec3→Bilin) {p : BridgeS} (hp : p∈bridgeChart₁.source) :
    gluedForm G₁ G₂ p=chartPull bridgeChart₁ G₁ p := by simp [gluedForm,hp]
private theorem gluedForm_right (G₁ G₂ : Vec3→Bilin)
    (hO : ∀ p∈bridgeChart₁.source, p∈bridgeChart₂.source→chartPull bridgeChart₁ G₁ p=chartPull bridgeChart₂ G₂ p)
    {p : BridgeS} (hp : p∈bridgeChart₂.source) :
    gluedForm G₁ G₂ p=chartPull bridgeChart₂ G₂ p := by
  by_cases h : p∈bridgeChart₁.source
  · rw [gluedForm_left G₁ G₂ h,hO p h hp]
  · simp [gluedForm,h]

private theorem gluedForm_smooth (G₁ G₂ : Vec3→Bilin)
    (hG₁ : ∀ u∈bridgeChart₁.target,ContDiffAt ℝ ∞ G₁ u)
    (hG₂ : ∀ u∈bridgeChart₂.target,ContDiffAt ℝ ∞ G₂ u)
    (hO : ∀ p∈bridgeChart₁.source,p∈bridgeChart₂.source→chartPull bridgeChart₁ G₁ p=chartPull bridgeChart₂ G₂ p) :
    ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ,Bilin)) ∞ (fun p=>TotalSpace.mk' Bilin p (gluedForm G₁ G₂ p)) := by
  apply AtlasChart.bilinearSection_smooth_of_fields
  intro d hd p hp v w
  rcases allCharts p with h₁|h₂
  · have H:=chartPull_pair_smooth chart₁_atlas hd h₁ hp G₁ (hG₁ _ (bridgeChart₁.map_source h₁)) v w
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [bridgeChart₁.open_source.mem_nhds h₁] with q hq
    rw [gluedForm_left G₁ G₂ hq]
  · have H:=chartPull_pair_smooth chart₂_atlas hd h₂ hp G₂ (hG₂ _ (bridgeChart₂.map_source h₂)) v w
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [bridgeChart₂.open_source.mem_nhds h₂] with q hq
    rw [gluedForm_right G₁ G₂ hO hq]

private theorem rho_omega1 {u : Vec3} (hu : u∈bridgeChart₁.target) : 0<torusRhoSq3 u := by
  rw [bridgeChart₁_target] at hu
  exact rhoSq_pos_of_tube ((show bridgeR u<bridgeWStar-10 from hu).trans (by linarith [wStar_range.2]))
private theorem rho_omega2 {u : Vec3} (hu : u∈bridgeChart₂.target) : 0<torusRhoSq3 u := by
  rw [bridgeChart₂_target] at hu
  exact rhoSq_pos_of_tube (hu.1.trans (by norm_num))

private def bridgeMetricForm := gluedForm gNorth gSouth
private def bridgeSecondForm := gluedForm kNorth kSouth
private theorem gRight {p : BridgeS} (hp : p∈bridgeChart₂.source) :
    bridgeMetricForm p=chartPull bridgeChart₂ gSouth p :=
  gluedForm_right _ _ (fun _ a b=>(forms_overlap a b).1) hp
private theorem kRight {p : BridgeS} (hp : p∈bridgeChart₂.source) :
    bridgeSecondForm p=chartPull bridgeChart₂ kSouth p :=
  gluedForm_right _ _ (fun _ a b=>(forms_overlap a b).2) hp
private theorem gLeft {p : BridgeS} (hp : p∈bridgeChart₁.source) :
    bridgeMetricForm p=chartPull bridgeChart₁ gNorth p := gluedForm_left _ _ hp
private theorem kLeft {p : BridgeS} (hp : p∈bridgeChart₁.source) :
    bridgeSecondForm p=chartPull bridgeChart₁ kNorth p := gluedForm_left _ _ hp

private theorem bridgeMetric_positive (p : BridgeS) {v : TangentSpace I₃ p} (hv : v≠0) :
    0<bridgeMetricForm p v v := by
  rcases allCharts p with h₁|h₂
  · rw [gLeft h₁]
    unfold chartPull
    simp only [ContinuousLinearMap.bilinearComp_apply]
    apply gNorth_positive (bridgeChart₁_target ▸ bridgeChart₁.map_source h₁)
    exact fun h=>hv ((AtlasChart.deriv_invertible bridgeChart₁ chart₁_atlas h₁).injective (h.trans (map_zero _).symm))
  · rw [gRight h₂]
    unfold chartPull
    simp only [ContinuousLinearMap.bilinearComp_apply]
    apply gSouth_positive (rho_omega2 (bridgeChart₂.map_source h₂))
    exact fun h=>hv ((AtlasChart.deriv_invertible bridgeChart₂ chart₂_atlas h₂).injective (h.trans (map_zero _).symm))

private def bridgeMetric : PseudoRiemannianMetric I₃ BridgeS where
  form:=bridgeMetricForm
  smooth_form:=gluedForm_smooth _ _ (fun _ h=>gNorth_smooth (rho_omega1 h)) (fun _ h=>gSouth_smooth (rho_omega2 h))
    (fun _ h₁ h₂=>(forms_overlap h₁ h₂).1)
  symmetric p v w := by
    rcases allCharts p with h₁|h₂
    · rw [gLeft h₁]; unfold chartPull; simp only [ContinuousLinearMap.bilinearComp_apply,gNorth_apply]; ring
    · rw [gRight h₂]; unfold chartPull; simp only [ContinuousLinearMap.bilinearComp_apply,gSouth_apply]; ring
  nondegenerate p := by
    intro v w he
    by_contra h
    have hzero : bridgeMetricForm p (v-w)=0 := by rw [map_sub,he,sub_self]
    have H:=bridgeMetric_positive p (sub_ne_zero.mpr h)
    rw [hzero,zero_apply] at H
    exact (lt_irrefl _ H)

private theorem bridgeSecond_smooth : ContMDiff I₃ (ModelWithCorners.prod I₃ 𝓘(ℝ,Bilin)) ∞
    (fun p=>TotalSpace.mk' Bilin p (bridgeSecondForm p)) :=
  gluedForm_smooth _ _ (fun _ h=>kNorth_smooth (rho_omega1 h)) (fun _ h=>kSouth_smooth (rho_omega2 h))
    (fun _ h₁ h₂=>(forms_overlap h₁ h₂).2)
private theorem bridgeSecond_symm (p : BridgeS) (v w : TangentSpace I₃ p) :
    bridgeSecondForm p v w=bridgeSecondForm p w v := by
  rcases allCharts p with h₁|h₂
  · rw [kLeft h₁]; unfold chartPull; simp only [ContinuousLinearMap.bilinearComp_apply,kNorth_apply]; ring
  · rw [kRight h₂]; unfold chartPull; simp only [ContinuousLinearMap.bilinearComp_apply,kSouth_apply]; ring

/-! The exact one-dimensional vacuum constraints in local flat and polar charts. -/

private def metricProfile (b : ℝ→ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  if i=1 then (b t)^2 else 1
private def secondProfile (b σ : ℝ→ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  if i=0 then σ t else if i=1 then σ t*(b t)^2 else 1-σ t
private def warpedMetric (b : ℝ→ℝ) : Sym2Field3 :=
  fun X=>Matrix.diagonal (fun i=>metricProfile b i (X 0))
private def warpedSecond (b σ : ℝ→ℝ) : Sym2Field3 :=
  fun X=>Matrix.diagonal (fun i=>secondProfile b σ i (X 0))
private def warpedDomain (b : ℝ→ℝ) : Set Vec3 := {X | 0<b (X 0)}

private theorem profile_smooth {b : ℝ→ℝ} (hb : ContDiff ℝ ∞ b) (i : Fin 3) :
    ContDiff ℝ ∞ (metricProfile b i) := by
  unfold metricProfile
  split_ifs
  · exact hb.pow 2
  · exact contDiff_const
private theorem secondProfile_smooth {b σ : ℝ→ℝ} (hb : ContDiff ℝ ∞ b) (hσ : ContDiff ℝ ∞ σ) (i : Fin 3) :
    ContDiff ℝ ∞ (secondProfile b σ i) := by
  unfold secondProfile
  split_ifs
  · exact hσ
  · exact hσ.mul (hb.pow 2)
  · exact contDiff_const.sub hσ

private theorem pderiv_line {f : ℝ→ℝ} {X : Vec3} {v : ℝ}
    (hf : HasDerivAt f v (X 0)) (i : Fin 3) :
    pderiv3 i (fun Y=>f (Y 0)) X=(if i=0 then v else 0) := by
  have H := hf.comp_hasFDerivAt X (c3 0).hasFDerivAt
  change HasFDerivAt (fun Y=>f (Y 0)) _ X at H
  unfold pderiv3
  rw [H.fderiv]
  fin_cases i <;> simp [basisVec3]

private theorem pderiv_diagonal (f : Fin 3→ℝ→ℝ) (X : Vec3) (i j k : Fin 3)
    (hf : ∀ i,DifferentiableAt ℝ (f i) (X 0)) :
    pderiv3 i (fun Y=>Matrix.diagonal (fun a=>f a (Y 0)) j k) X=
      if j=k ∧ i=0 then deriv (f j) (X 0) else 0 := by
  by_cases h : j=k
  · subst k
    simp only [Matrix.diagonal_apply_eq, true_and]
    exact pderiv_line (hf j).hasDerivAt i
  · rw [ite_eq_right (fun h'=>h h'.1)]
    have he : (fun Y : Vec3=>Matrix.diagonal (fun a=>f a (Y 0)) j k)=(fun _=>0) := by
      funext Y; exact Matrix.diagonal_apply_ne' _ (Ne.symm h)
    rw [he]
    simp [pderiv3]

private theorem warped_inv {b : ℝ→ℝ} {X : Vec3} (hX : X∈warpedDomain b) :
    (warpedMetric b X)⁻¹=Matrix.diagonal (fun i=>if i=1 then (b (X 0))⁻¹^2 else 1) := by
  have hb : 0<b (X 0) := hX
  apply Matrix.inv_eq_right_inv
  unfold warpedMetric
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricProfile,Matrix.diagonal]; field_simp [hb.ne']

private theorem warped_posDef {b : ℝ→ℝ} {X : Vec3} (hX : X∈warpedDomain b) :
    (warpedMetric b X).PosDef := by
  unfold warpedMetric
  rw [Matrix.posDef_diagonal_iff]
  intro i
  unfold metricProfile
  split_ifs
  · exact sq_pos_of_pos hX
  · norm_num

private def gammaProfile (b : ℝ→ℝ) (c a d : Fin 3) (t : ℝ) : ℝ :=
  if c=0 ∧ a=1 ∧ d=1 then -b t*deriv b t
  else if c=1 ∧ ((a=0 ∧ d=1)∨(a=1 ∧ d=0)) then deriv b t/b t else 0

private theorem warped_chris {b : ℝ→ℝ} (hb : ContDiff ℝ ∞ b) {X : Vec3}
    (hX : X∈warpedDomain b) (c a d : Fin 3) :
    christoffel3 (warpedMetric b) X c a d=gammaProfile b c a d (X 0) := by
  have hB : 0<b (X 0) := hX
  have hp (i j k : Fin 3) :
      pderiv3 i (fun Y=>warpedMetric b Y j k) X=
        if j=k ∧ i=0 ∧ j=1 then 2*b (X 0)*deriv b (X 0) else 0 := by
    rw [show (fun Y=>warpedMetric b Y j k)=(fun Y=>Matrix.diagonal (fun a=>metricProfile b a (Y 0)) j k) from rfl,
      pderiv_diagonal _ _ _ _ _ (fun l=>((profile_smooth hb l).differentiable (by simp)).differentiableAt)]
    by_cases h : j=k ∧ i=0
    · rw [ite_eq_left h]
      by_cases hj : j=1
      · rw [show (metricProfile b j)=(fun t=>b t^2) from by funext; simp [metricProfile,hj]]
        rw [ite_eq_left ⟨h.1,h.2,hj⟩]
        have H : HasDerivAt (fun t=>b t^2) _ (X 0) := ((hb.differentiable (by simp)).differentiableAt.hasDerivAt.pow 2)
        rw [H.deriv]
        ring
      · rw [show (metricProfile b j)=(fun _=>1) from by funext; simp [metricProfile,hj]]
        simp [hj]
    · rw [ite_eq_right h,ite_eq_right (fun h' => h ⟨h'.1,h'.2.1⟩)]
  unfold christoffel3
  simp_rw [hp]
  rw [warped_inv hX]
  fin_cases c <;> fin_cases a <;> fin_cases d <;>
    norm_num [gammaProfile,Fin.sum_univ_three,Matrix.diagonal] <;>
    field_simp [hB.ne']

private def gammaRate (b : ℝ→ℝ) (c a d : Fin 3) (t : ℝ) : ℝ :=
  if c=0 ∧ a=1 ∧ d=1 then -((deriv b t)^2+b t*deriv (deriv b) t)
  else if c=1 ∧ ((a=0 ∧ d=1)∨(a=1 ∧ d=0)) then
    (deriv (deriv b) t*b t-(deriv b t)^2)/(b t)^2 else 0

private theorem gammaProfile_deriv {b : ℝ→ℝ} (hb : ContDiff ℝ ∞ b) {t : ℝ} (ht : 0<b t)
    (c a d : Fin 3) : HasDerivAt (gammaProfile b c a d) (gammaRate b c a d t) t := by
  have hB : HasDerivAt b (deriv b t) t := ((hb.differentiable (by simp)).differentiableAt).hasDerivAt
  have hD : DifferentiableAt ℝ (deriv b) t :=
    (((contDiff_infty_iff_deriv.mp hb).2).differentiable (by simp)).differentiableAt
  unfold gammaProfile gammaRate
  split_ifs
  · have H := (hB.mul hD.hasDerivAt).neg
    change HasDerivAt (fun x=> -(b x*deriv b x)) _ t at H
    simpa [pow_two] using H
  · have H := hD.hasDerivAt.div hB ht.ne'
    change HasDerivAt (fun x=>deriv b x/b x) _ t at H
    convert H using 1
    ring
  · exact hasDerivAt_const t (0:ℝ)

private theorem warped_chris_rate {b : ℝ→ℝ} (hb : ContDiff ℝ ∞ b) {X : Vec3}
    (hX : X∈warpedDomain b) (i c a d : Fin 3) :
    pderiv3 i (fun Y=>christoffel3 (warpedMetric b) Y c a d) X=
      if i=0 then gammaRate b c a d (X 0) else 0 := by
  have hO : IsOpen (warpedDomain b) := isOpen_lt continuous_const (hb.continuous.comp (c3 0).continuous)
  have he : (fun Y=>christoffel3 (warpedMetric b) Y c a d)=ᶠ[𝓝 X]
      (fun Y=>gammaProfile b c a d (Y 0)) :=
    eventuallyEq_of_mem (hO.mem_nhds hX) (fun Y hY=>warped_chris hb hY c a d)
  unfold pderiv3 at ⊢
  rw [he.fderiv_eq]
  exact pderiv_line (gammaProfile_deriv hb hX c a d) i

private theorem warped_ricci_diag {b : ℝ→ℝ} (hb : ContDiff ℝ ∞ b) {X : Vec3}
    (hX : X∈warpedDomain b) (i : Fin 3) : ricci3 (warpedMetric b) X i i=
      if i=0 then -deriv (deriv b) (X 0)/b (X 0)
      else if i=1 then -b (X 0)*deriv (deriv b) (X 0) else 0 := by
  have hB : 0<b (X 0) := hX
  unfold ricci3
  simp_rw [warped_chris hb hX,warped_chris_rate hb hX]
  fin_cases i <;> norm_num [Fin.sum_univ_three,gammaProfile,gammaRate] <;>
    field_simp [hB.ne'] <;> ring

private theorem warped_scalar {b : ℝ→ℝ} (hb : ContDiff ℝ ∞ b) {X : Vec3} (hX : X∈warpedDomain b) :
    scalarCurvature3 (warpedMetric b) X= -2*deriv (deriv b) (X 0)/b (X 0) := by
  have hB : 0<b (X 0) := hX
  unfold scalarCurvature3
  rw [warped_inv hX]
  simp only [Fin.sum_univ_three,Matrix.diagonal]
  norm_num [warped_ricci_diag hb hX]
  field_simp [hB.ne']
  ring

private theorem warped_trace {b σ : ℝ→ℝ} {X : Vec3} (hX : X∈warpedDomain b) :
    covTrace3 (warpedMetric b) (warpedSecond b σ) X=σ (X 0)+1 := by
  have hB : 0<b (X 0) := hX
  unfold covTrace3
  rw [warped_inv hX]
  norm_num [Fin.sum_univ_three,warpedSecond,secondProfile,Matrix.diagonal]
  field_simp [hB.ne']
  ring

private theorem warped_normSq {b σ : ℝ→ℝ} {X : Vec3} (hX : X∈warpedDomain b) :
    covNormSq3 (warpedMetric b) (warpedSecond b σ) X=2*(σ (X 0))^2+(1-σ (X 0))^2 := by
  have hB : 0<b (X 0) := hX
  unfold covNormSq3
  rw [warped_inv hX]
  norm_num [Fin.sum_univ_three,warpedSecond,secondProfile,Matrix.diagonal]
  field_simp [hB.ne']
  ring

private theorem warped_div {b σ : ℝ→ℝ} (hb : ContDiff ℝ ∞ b) (hσ : ContDiff ℝ ∞ σ)
    {X : Vec3} (hX : X∈warpedDomain b) (i : Fin 3) :
    covDiv3 (warpedMetric b) (warpedSecond b σ) X i=
      if i=0 then deriv σ (X 0) else 0 := by
  have hB : 0<b (X 0) := hX
  have hp (a j k : Fin 3) :
    pderiv3 a (fun Y=>warpedSecond b σ Y j k) X=
      if j=k ∧ a=0 then
        (if j=0 then deriv σ (X 0)
         else if j=1 then deriv σ (X 0)*b (X 0)^2+σ (X 0)*(2*b (X 0)*deriv b (X 0))
         else -deriv σ (X 0)) else 0 := by
    rw [show (fun Y=>warpedSecond b σ Y j k)=(fun Y=>Matrix.diagonal (fun a=>secondProfile b σ a (Y 0)) j k) from rfl,
      pderiv_diagonal _ _ _ _ _ (fun l=>((secondProfile_smooth hb hσ l).differentiable (by simp)).differentiableAt)]
    unfold secondProfile
    by_cases h : j=k ∧ a=0
    · rw [ite_eq_left h,ite_eq_left h]
      split_ifs
      · rfl
      · have H : HasDerivAt (fun t=>σ t*b t^2) _ (X 0) :=
          ((hσ.differentiable (by simp)).differentiableAt.hasDerivAt).mul
            ((hb.differentiable (by simp)).differentiableAt.hasDerivAt.pow 2)
        rw [H.deriv]
        ring
      · have H : HasDerivAt (fun t=>1-σ t) _ (X 0) :=
          (hasDerivAt_const (X 0) (1:ℝ)).sub ((hσ.differentiable (by simp)).differentiableAt.hasDerivAt)
        rw [H.deriv]
        ring
    · simp [h]
  unfold covDiv3
  rw [warped_inv hX]
  simp_rw [hp,warped_chris hb hX]
  fin_cases i
  · norm_num [Fin.sum_univ_three,warpedSecond,secondProfile,Matrix.diagonal,gammaProfile]
    field_simp [hB.ne']
    ring
    simp
  · norm_num [Fin.sum_univ_three,warpedSecond,secondProfile,Matrix.diagonal,gammaProfile]
  · norm_num [Fin.sum_univ_three,warpedSecond,secondProfile,Matrix.diagonal,gammaProfile]

private theorem warped_constraints {b σ : ℝ→ℝ} (hb : ContDiff ℝ ∞ b) (hσ : ContDiff ℝ ∞ σ)
    {U : Set Vec3} (hU : U⊆warpedDomain b)
    (hODE : ∀ X∈U,deriv (deriv b) (X 0)=σ (X 0)*(2-σ (X 0))*b (X 0)) :
    SatisfiesVacuumConstraints3 (warpedMetric b) (warpedSecond b σ) U where
  riemannian X hX:=warped_posDef (hU hX)
  symExtrinsic X _:=by unfold warpedSecond; exact Matrix.isSymm_diagonal _
  hamiltonian X hX:=by
    have hB : 0<b (X 0) := hU hX
    rw [warped_scalar hb (hU hX),warped_trace (hU hX),warped_normSq (hU hX),hODE X hX]
    field_simp [hB.ne']
    ring
  momentum X hX i:=by
    have hO : IsOpen (warpedDomain b) := isOpen_lt continuous_const (hb.continuous.comp (c3 0).continuous)
    have he : (covTrace3 (warpedMetric b) (warpedSecond b σ))=ᶠ[𝓝 X](fun Y=>σ (Y 0)+1) :=
      eventuallyEq_of_mem (hO.mem_nhds (hU hX)) fun Y hY=>warped_trace hY
    rw [warped_div hb hσ (hU hX)]
    have H : pderiv3 i (covTrace3 (warpedMetric b) (warpedSecond b σ)) X=
        if i=0 then deriv σ (X 0) else 0 := by
      unfold pderiv3
      rw [he.fderiv_eq]
      exact pderiv_line (((hσ.differentiable (by simp)).differentiableAt).hasDerivAt.add_const 1) i
    rw [H,sub_self]

private def diagBilin (a : Fin 3→ℝ) : Bilin :=
  a 0•sqForm (c3 0)+a 1•sqForm (c3 1)+a 2•sqForm (c3 2)
private theorem diagBilin_apply (a : Fin 3→ℝ) (v w : Vec3) :
    diagBilin a v w=a 0*v 0*w 0+a 1*v 1*w 1+a 2*v 2*w 2 := by
  simp only [diagBilin,add_apply,_root_.smul_apply,smul_eq_mul,sqForm_apply]
  change a 0*(v 0*w 0)+a 1*(v 1*w 1)+a 2*(v 2*w 2)=_
  ring
private theorem diagBilin_basis (a : Fin 3→ℝ) (i j : Fin 3) :
    diagBilin a (basisVec3 i) (basisVec3 j)=Matrix.diagonal a i j := by
  rw [diagBilin_apply]
  fin_cases i <;> fin_cases j <;> simp [basisVec3_apply,Matrix.diagonal]

private def warpedBilin (b : ℝ→ℝ) (u : Vec3) : Bilin := diagBilin (fun i=>metricProfile b i (u 0))
private def warpedKBilin (b σ : ℝ→ℝ) (u : Vec3) : Bilin := diagBilin (fun i=>secondProfile b σ i (u 0))

private theorem warpedBilin_apply (b : ℝ→ℝ) (u v w : Vec3) :
    warpedBilin b u v w=v 0*w 0+(b (u 0))^2*v 1*w 1+v 2*w 2 := by
  rw [warpedBilin,diagBilin_apply]
  norm_num [metricProfile]
private theorem warpedKBilin_apply (b σ : ℝ→ℝ) (u v w : Vec3) :
    warpedKBilin b σ u v w=σ (u 0)*v 0*w 0+σ (u 0)*(b (u 0))^2*v 1*w 1+(1-σ (u 0))*v 2*w 2 := by
  rw [warpedKBilin,diagBilin_apply]
  norm_num [secondProfile]

private theorem hasFDerivAt_mk3 {f g h : Vec3→ℝ} {F G H : Vec3→L[ℝ] ℝ} {u : Vec3}
    (hf : HasFDerivAt f F u) (hg : HasFDerivAt g G u) (hh : HasFDerivAt h H u) :
    HasFDerivAt (fun X=>mkVec3 (f X) (g X) (h X))
      (F.smulRight (basisVec3' 0)+G.smulRight (basisVec3' 1)+H.smulRight (basisVec3' 2)) u := by
  unfold mkVec3
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

private theorem flatForward_derivative {c s : ℝ} (hcs : c^2+s^2=1) {u : Vec3} (hu : u∈flatSource c s)
    (v : Vec3) :
    fderiv ℝ (flatForward c s) u v=mkVec3 (dX3 u v) (dY3 v) (dZ3 u v) := by
  have hφ:= (hasFDerivAt_rotPhi hcs hu).const_mul 5
  have H := hasFDerivAt_mk3 (bridgeX_deriv (flatSource_rho hcs hu)) (bridgeY_deriv u) hφ
  change HasFDerivAt (flatForward c s) _ u at H
  rw [H.fderiv]
  unfold mkVec3
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,_root_.smul_apply,smul_eq_mul]
  rw [show (5:ℝ)*(1/5*dZ3 u v)=dZ3 u v by ring]

private theorem flatForward_minorRadius (c s : ℝ) (u : Vec3) :
    torusRho3 (flatForward c s u)=bridgeR u := by
  unfold torusRho3 torusRhoSq3 flatForward bridgeR bridgeRSq
  simp
private theorem flatForward_minorSq (c s : ℝ) (u : Vec3) :
    torusRhoSq3 (flatForward c s u)=bridgeRSq u := by
  unfold torusRhoSq3 flatForward bridgeRSq
  simp

private def affineToPolar (X : Vec3) : Vec3 := mkVec3 (X 0+5000) (X 2/5) (X 1)
private def affineFromPolar (X : Vec3) : Vec3 := mkVec3 (X 0-5000) (X 2) (5*X 1)
private theorem affineToPolar_smooth : ContDiff ℝ ∞ affineToPolar := by
  unfold affineToPolar
  exact contDiff_mkVec3 ((c3 0).contDiff.add contDiff_const) ((c3 2).contDiff.div_const _) (c3 1).contDiff
private theorem affineFromPolar_smooth : ContDiff ℝ ∞ affineFromPolar := by
  unfold affineFromPolar
  exact contDiff_mkVec3 ((c3 0).contDiff.sub contDiff_const) (c3 2).contDiff
    (contDiff_const.mul (c3 1).contDiff)
private def affinePolar : Vec3 ≃ₜ Vec3 where
  toFun:=affineToPolar
  invFun:=affineFromPolar
  left_inv:=by
    intro X; apply PiLp.ext; intro i
    fin_cases i
    · simp [affineToPolar,affineFromPolar]
    · simp [affineToPolar,affineFromPolar]
    · simp [affineToPolar,affineFromPolar]; ring
  right_inv:=by intro X; apply PiLp.ext; intro i; fin_cases i <;> simp [affineToPolar,affineFromPolar]
  continuous_toFun:=affineToPolar_smooth.continuous
  continuous_invFun:=affineFromPolar_smooth.continuous

private def polarRaw (c s : ℝ) (hcs : c^2+s^2=1) : OpenPartialHomeomorph Vec3 Vec3 :=
  (flatRaw c s hcs).trans affinePolar.toOpenPartialHomeomorph
private theorem polarRaw_source (c s : ℝ) (hcs : c^2+s^2=1) : (polarRaw c s hcs).source=flatSource c s := by
  simp [polarRaw,flatRaw]
private theorem polarRaw_apply (c s : ℝ) (hcs : c^2+s^2=1) (u : Vec3) :
    polarRaw c s hcs u=mkVec3 (torusRho3 u) (rotPhi c s u) (u 2) := by
  change affineToPolar (flatForward c s u)=_
  apply PiLp.ext; intro i; fin_cases i <;> simp [affineToPolar,flatForward,bridgeX,bridgeY]
private theorem polarRaw_smooth {c s : ℝ} (hcs : c^2+s^2=1) {u : Vec3} (hu : u∈(polarRaw c s hcs).source) :
    ContDiffAt ℝ ∞ (polarRaw c s hcs) u :=
  affineToPolar_smooth.contDiffAt.comp u (flatForward_smooth hcs (polarRaw_source c s hcs ▸ hu))
private theorem polarRaw_inv_smooth {c s : ℝ} (hcs : c^2+s^2=1) (u : Vec3) :
    ContDiffAt ℝ ∞ (polarRaw c s hcs).symm u :=
  (flatBackward_smooth c s).contDiffAt.comp u affineFromPolar_smooth.contDiffAt
private theorem polarRaw_derivative {c s : ℝ} (hcs : c^2+s^2=1) {u : Vec3} (hu : u∈(polarRaw c s hcs).source)
    (v : Vec3) :
    fderiv ℝ (polarRaw c s hcs) u v=mkVec3 (dX3 u v) ((1/5:ℝ)*dZ3 u v) (v 2) := by
  have hu' : u∈flatSource c s := polarRaw_source c s hcs ▸ hu
  have H:=hasFDerivAt_mk3 (hasFDerivAt_torusRho3 (flatSource_rho hcs hu'))
    (hasFDerivAt_rotPhi hcs hu') (c3 2).hasFDerivAt
  have he : (polarRaw c s hcs:Vec3→Vec3)=(fun u=>mkVec3 (torusRho3 u) (rotPhi c s u) (u 2)) :=
    funext (polarRaw_apply c s hcs)
  change HasFDerivAt (fun u=>mkVec3 (torusRho3 u) (rotPhi c s u) (u 2)) _ u at H
  rw [he,H.fderiv]
  unfold mkVec3
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,_root_.smul_apply,smul_eq_mul]
  rfl

private theorem flatSouth_forms {c s : ℝ} (hcs : c^2+s^2=1) {u : Vec3} (hu : u∈flatSource c s)
    (v w : Vec3) :
    let d:=flatForward c s
    let L:=fderiv ℝ d u
    gSouth u v w=warpedBilin (fun _=>1) (d u) (L v) (L w) ∧
    kSouth u v w=warpedKBilin (fun _=>1) (fun _=>2) (d u) (L v) (L w) := by
  dsimp only
  rw [gSouth_apply,kSouth_apply,warpedBilin_apply,warpedKBilin_apply,flatForward_derivative hcs hu,
    flatForward_derivative hcs hu]
  norm_num
  ring

private theorem flatNorth_forms {c s : ℝ} (hcs : c^2+s^2=1) {u : Vec3} (hu : u∈flatSource c s)
    (hr : bridgeR u≤1000) (v w : Vec3) :
    let d:=flatForward c s
    let L:=fderiv ℝ d u
    gNorth u v w=warpedBilin (fun _=>1) (d u) (L v) (L w) ∧
    kNorth u v w=warpedKBilin (fun _=>1) (fun _=>0) (d u) (L v) (L w) := by
  dsimp only
  rw [(gNorth_small hr v w).1,(gNorth_small hr v w).2,gSouth_apply,warpedBilin_apply,warpedKBilin_apply,
    flatForward_derivative hcs hu,flatForward_derivative hcs hu]
  norm_num

private theorem polarNorth_forms {c s a e : ℝ} (hcs : c^2+s^2=1) (hae : a^2+e^2=1)
    {u : Vec3} (hu : u∈flatSource c s) (hp : flatForward c s u∈(polarRaw a e hae).source)
    (v w : Vec3) :
    let d:=polarRaw a e hae∘flatForward c s
    let L:=fderiv ℝ d u
    gNorth u v w=warpedBilin bridgeB (d u) (L v) (L w) ∧
    kNorth u v w=warpedKBilin bridgeB bridgeS (d u) (L v) (L w) := by
  let F:=flatForward c s
  let G:=polarRaw a e hae
  let d:=G∘F
  have hR : 0<bridgeR u := by
    rw [←flatForward_minorRadius c s u]
    exact Real.sqrt_pos.mpr (flatSource_rho hae (polarRaw_source a e hae ▸ hp))
  have hD : @Eq (Vec3→L[ℝ]Vec3) (fderiv ℝ d u)
      ((fderiv ℝ G (F u)).comp (fderiv ℝ F u)) :=
    fderiv_comp u ((polarRaw_smooth hae hp).differentiableAt (by simp))
      ((flatForward_smooth hcs hu).differentiableAt (by simp))
  have hL (v₁ : Vec3) : fderiv ℝ d u v₁=
      mkVec3 (dRad u v₁) (dAng u v₁/(bridgeR u)^2) (dZ3 u v₁) := by
    rw [hD,ContinuousLinearMap.comp_apply,flatForward_derivative hcs hu,polarRaw_derivative hae hp]
    have h0 : dX3 (F u) (mkVec3 (dX3 u v₁) (dY3 v₁) (dZ3 u v₁))=dRad u v₁ := by
      rw [dX3_apply]
      unfold F flatForward dRad
      simp only [mkVec3_zero,mkVec3_one,add_apply,_root_.smul_apply,smul_eq_mul]
      rw [show torusRho3 (mkVec3 (bridgeX u) (bridgeY u) (5*rotPhi c s u))=bridgeR u from flatForward_minorRadius c s u]
      ring
    have h1 : (1/5:ℝ)*dZ3 (F u) (mkVec3 (dX3 u v₁) (dY3 v₁) (dZ3 u v₁))=dAng u v₁/(bridgeR u)^2 := by
      rw [dZ3_apply]
      unfold F flatForward dAng
      simp only [mkVec3_zero,mkVec3_one,sub_apply,_root_.smul_apply,smul_eq_mul]
      rw [show torusRhoSq3 (mkVec3 (bridgeX u) (bridgeY u) (5*rotPhi c s u))=bridgeRSq u from flatForward_minorSq c s u,
        ←bridgeR_sq]
      ring
    rw [h0,h1,mkVec3_two]
  have hR' : d u 0=bridgeR u := by
    change G (F u) 0=_
    unfold G
    rw [polarRaw_apply,mkVec3_zero]
    exact flatForward_minorRadius c s u
  change _=warpedBilin bridgeB (d u) (fderiv ℝ d u v) (fderiv ℝ d u w) ∧
    _=warpedKBilin bridgeB bridgeS (d u) (fderiv ℝ d u v) (fderiv ℝ d u w)
  rw [gNorth_polar hR,kNorth_polar hR,warpedBilin_apply,warpedKBilin_apply,hR',hL v,hL w]
  simp only [mkVec3_zero,mkVec3_one,mkVec3_two]
  constructor <;> ring

private theorem chartPull_comp_eq {c : OpenPartialHomeomorph BridgeS Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ BridgeS) (d : OpenPartialHomeomorph Vec3 Vec3)
    {p : BridgeS} (hp : p∈(c.trans d).source) (hd : ContDiffAt ℝ ∞ d (c p))
    (A B : Vec3→Bilin)
    (h : ∀ v w : Vec3,A (c p) v w=B (d (c p)) (fderiv ℝ d (c p) v) (fderiv ℝ d (c p) w)) :
    chartPull c A p=chartPull (c.trans d) B p := by
  have hC : @Eq (TangentSpace I₃ p→L[ℝ]Vec3) (mfderiv I₃ I₃ (c.trans d) p)
      ((mfderiv I₃ I₃ d (c p)).comp (mfderiv I₃ I₃ c p)) :=
    mfderiv_comp p (hd.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiffAt_of_mem_maximalAtlas hc hp.1).mdifferentiableAt (by simp))
  have hV (v : TangentSpace I₃ p) : mfderiv I₃ I₃ (c.trans d) p v=
      fderiv ℝ d (c p) (mfderiv I₃ I₃ c p v) := by
    have H := DFunLike.congr_fun hC v
    change _=mfderiv I₃ I₃ d (c p) (mfderiv I₃ I₃ c p v) at H
    rw [mfderiv_eq_fderiv] at H
    exact H
  ext v w
  change A (c p) (mfderiv I₃ I₃ c p v) (mfderiv I₃ I₃ c p w)=
    B (d (c p)) (mfderiv I₃ I₃ (c.trans d) p v) (mfderiv I₃ I₃ (c.trans d) p w)
  rw [hV,hV]
  exact h _ _

private theorem chart_coordinates {c : OpenPartialHomeomorph BridgeS Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ BridgeS) (A : Vec3→Bilin)
    (G : ∀ p:BridgeS,TangentSpace I₃ p→L[ℝ] TangentSpace I₃ p→L[ℝ] ℝ)
    {Y : Vec3} (hY : Y∈c.target) (h : G (c.symm Y)=chartPull c A (c.symm Y)) :
    formCoordinates c G Y=(fun i j=>A Y (basisVec3 i) (basisVec3 j)) := by
  ext i j
  rw [formCoordinates_eq_chartBilin c hc G hY]
  have he : chartBilin3 c G Y=chartBilin3 c (chartPull c A) Y := by
    unfold chartBilin3
    exact congrArg (fun L=>L.bilinearComp (mfderiv I₃ I₃ c.symm Y) (mfderiv I₃ I₃ c.symm Y)) h
  rw [he,chartPull_bilin_eq hc A hY]

private theorem chart_warped_coords {c : OpenPartialHomeomorph BridgeS Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ BridgeS) (b σ : ℝ→ℝ)
    {U : Set Vec3} (hU : U⊆c.target)
    (hG : ∀ Y∈U,bridgeMetricForm (c.symm Y)=chartPull c (warpedBilin b) (c.symm Y))
    (hK : ∀ Y∈U,bridgeSecondForm (c.symm Y)=chartPull c (warpedKBilin b σ) (c.symm Y)) :
    EqOn (formCoordinates c bridgeMetricForm) (warpedMetric b) U ∧
    EqOn (formCoordinates c bridgeSecondForm) (warpedSecond b σ) U := by
  constructor
  · intro Y hY
    rw [chart_coordinates hc _ _ (hU hY) (hG Y hY)]
    ext i j
    exact diagBilin_basis _ i j
  · intro Y hY
    rw [chart_coordinates hc _ _ (hU hY) (hK Y hY)]
    ext i j
    exact diagBilin_basis _ i j

private def LocalConstraintAt (p : BridgeS) : Prop :=
  ∃ c : OpenPartialHomeomorph BridgeS Vec3,
    c∈IsManifold.maximalAtlas I₃ ∞ BridgeS ∧ p∈c.source ∧
    (formCoordinates c bridgeMetric.form (c p)).PosDef ∧
    scalarCurvature3 (formCoordinates c bridgeMetric.form) (c p)+
      (covTrace3 (formCoordinates c bridgeMetric.form) (formCoordinates c bridgeSecondForm) (c p))^2-
      covNormSq3 (formCoordinates c bridgeMetric.form) (formCoordinates c bridgeSecondForm) (c p)=0 ∧
    ∀ i : Fin 3,
      covDiv3 (formCoordinates c bridgeMetric.form) (formCoordinates c bridgeSecondForm) (c p) i-
      pderiv3 i (covTrace3 (formCoordinates c bridgeMetric.form) (formCoordinates c bridgeSecondForm)) (c p)=0

private theorem local_from_warped {p : BridgeS} {c : OpenPartialHomeomorph BridgeS Vec3}
    (hc : c∈IsManifold.maximalAtlas I₃ ∞ BridgeS) (hp : p∈c.source)
    (b σ : ℝ→ℝ) {U : Set Vec3} (hOpen : IsOpen U) (hU : U⊆c.target) (hpU : c p∈U)
    (hG : ∀ Y∈U,bridgeMetricForm (c.symm Y)=chartPull c (warpedBilin b) (c.symm Y))
    (hK : ∀ Y∈U,bridgeSecondForm (c.symm Y)=chartPull c (warpedKBilin b σ) (c.symm Y))
    (hC : SatisfiesVacuumConstraints3 (warpedMetric b) (warpedSecond b σ) U) :
    LocalConstraintAt p := by
  obtain ⟨hg,hk⟩:=chart_warped_coords hc b σ hU hG hK
  have H:=local_constraints_congr hOpen hg.symm hk.symm hC
  exact ⟨c,hc,hp,H.riemannian _ hpU,H.hamiltonian _ hpU,H.momentum _ hpU⟩

private theorem flat_vacuum (σ : ℝ) (hσ : σ=0 ∨ σ=2) (U : Set Vec3) :
    SatisfiesVacuumConstraints3 (warpedMetric (fun _=>1)) (warpedSecond (fun _=>1) (fun _=>σ)) U := by
  apply warped_constraints contDiff_const contDiff_const
  · intro X _; change 0<(1:ℝ); norm_num
  · intro X _
    rcases hσ with rfl|rfl <;> simp

private theorem local_south {p : BridgeS} (hp : p∈bridgeChart₂.source) :
    LocalConstraintAt p := by
  let u:=bridgeChart₂ p
  have hρsq:=rho_omega2 (bridgeChart₂.map_source hp)
  have hρ : 0<torusRho3 u := Real.sqrt_pos.mpr hρsq
  let a:=u 0/torusRho3 u
  let e:=u 1/torusRho3 u
  have hae : a^2+e^2=1 := (center_rotation hρ).1
  let d:=flatRaw a e hae
  let c:=bridgeChart₂.trans d
  have hc : c∈IsManifold.maximalAtlas I₃ ∞ BridgeS :=
    chart_trans_atlas chart₂_atlas d (fun _=>flatForward_smooth hae) (fun _ _=>(flatBackward_smooth a e).contDiffAt)
  have hsrc : p∈c.source := ⟨hp,by change 0<rotXi a e u; rw [(center_rotation hρ).2]; exact hρ⟩
  apply local_from_warped hc hsrc (fun _=>1) (fun _=>2) c.open_target subset_rfl (c.map_source hsrc)
  · intro Y hY
    let q:=c.symm Y
    have hq : q∈c.source := c.map_target hY
    rw [gRight hq.1]
    exact chartPull_comp_eq chart₂_atlas d hq (flatForward_smooth hae hq.2) _ _
      (fun v w=>(flatSouth_forms hae hq.2 v w).1)
  · intro Y hY
    let q:=c.symm Y
    have hq : q∈c.source := c.map_target hY
    rw [kRight hq.1]
    exact chartPull_comp_eq chart₂_atlas d hq (flatForward_smooth hae hq.2) _ _
      (fun v w=>(flatSouth_forms hae hq.2 v w).2)
  · exact flat_vacuum 2 (Or.inr rfl) _

private theorem local_north_flat {p : BridgeS} (hp : p∈bridgeChart₁.source)
    (hr : bridgeR (bridgeChart₁ p)<1) : LocalConstraintAt p := by
  let u:=bridgeChart₁ p
  have hρsq:=rho_omega1 (bridgeChart₁.map_source hp)
  have hρ : 0<torusRho3 u := Real.sqrt_pos.mpr hρsq
  let a:=u 0/torusRho3 u
  let e:=u 1/torusRho3 u
  have hae : a^2+e^2=1 := (center_rotation hρ).1
  let d:=flatRaw a e hae
  let c:=bridgeChart₁.trans d
  let U : Set Vec3 := c.target∩{Y | Y 0^2+Y 1^2<1000000}
  have hO : IsOpen U := c.open_target.inter (isOpen_lt (((c3 0).continuous.pow 2).add ((c3 1).continuous.pow 2)) continuous_const)
  have hc : c∈IsManifold.maximalAtlas I₃ ∞ BridgeS :=
    chart_trans_atlas chart₁_atlas d (fun _=>flatForward_smooth hae) (fun _ _=>(flatBackward_smooth a e).contDiffAt)
  have hsrc : p∈c.source := ⟨hp,by change 0<rotXi a e u; rw [(center_rotation hρ).2]; exact hρ⟩
  have hY0 : c p∈U := by
    refine ⟨c.map_source hsrc,?_⟩
    change (flatForward a e (bridgeChart₁ p) 0)^2+(flatForward a e (bridgeChart₁ p) 1)^2<1000000
    simp only [flatForward,mkVec3_zero,mkVec3_one]
    change bridgeRSq (bridgeChart₁ p)<1000000
    rw [←bridgeR_sq]
    nlinarith [bridgeR_nonneg (bridgeChart₁ p)]
  have hR (Y : Vec3) (hY : Y∈U) : bridgeR (bridgeChart₁ (c.symm Y))≤1000 := by
    have hEq := c.right_inv hY.1
    change flatForward a e (bridgeChart₁ (c.symm Y))=Y at hEq
    have hS : bridgeRSq (bridgeChart₁ (c.symm Y))=Y 0^2+Y 1^2 := by
      rw [←flatForward_minorSq a e,hEq]
      rfl
    have H:=bridgeR_sq (bridgeChart₁ (c.symm Y))
    rw [hS] at H
    have hB : Y 0^2+Y 1^2<1000000 := hY.2
    nlinarith [bridgeR_nonneg (bridgeChart₁ (c.symm Y))]
  apply local_from_warped hc hsrc (fun _=>1) (fun _=>0) hO inter_subset_left hY0
  · intro Y hY
    let q := c.symm Y
    have hq : q∈c.source := c.map_target hY.1
    rw [gLeft hq.1]
    exact chartPull_comp_eq chart₁_atlas d hq (flatForward_smooth hae hq.2) _ _
      (fun v w=>(flatNorth_forms hae hq.2 (hR Y hY) v w).1)
  · intro Y hY
    let q := c.symm Y
    have hq : q∈c.source := c.map_target hY.1
    rw [kLeft hq.1]
    exact chartPull_comp_eq chart₁_atlas d hq (flatForward_smooth hae hq.2) _ _
      (fun v w=>(flatNorth_forms hae hq.2 (hR Y hY) v w).2)
  · exact flat_vacuum 0 (Or.inl rfl) U

private theorem local_north_polar {p : BridgeS} (hp : p∈bridgeChart₁.source)
    (hr : 0<bridgeR (bridgeChart₁ p)) : LocalConstraintAt p := by
  let u:=bridgeChart₁ p
  have hρsq:=rho_omega1 (bridgeChart₁.map_source hp)
  have hρ : 0<torusRho3 u := Real.sqrt_pos.mpr hρsq
  let a:=u 0/torusRho3 u
  let e:=u 1/torusRho3 u
  have hae : a^2+e^2=1 := (center_rotation hρ).1
  let F:=flatRaw a e hae
  let x:=F u
  have hx : 0<torusRho3 x := by change 0<torusRho3 (flatForward a e u); rw [flatForward_minorRadius]; exact hr
  let a':=x 0/torusRho3 x
  let e':=x 1/torusRho3 x
  have hae' : a'^2+e'^2=1 := (center_rotation hx).1
  let G:=polarRaw a' e' hae'
  let d:=F.trans G
  let c:=bridgeChart₁.trans d
  have hsm (Z : Vec3) (hZ : Z∈d.source) : ContDiffAt ℝ ∞ d Z :=
    (polarRaw_smooth hae' hZ.2).comp Z (flatForward_smooth hae hZ.1)
  have him (Z : Vec3) (_hZ : Z∈d.target) : ContDiffAt ℝ ∞ d.symm Z :=
    (flatBackward_smooth a e).contDiffAt.comp Z (polarRaw_inv_smooth hae' Z)
  have hc : c∈IsManifold.maximalAtlas I₃ ∞ BridgeS :=
    chart_trans_atlas chart₁_atlas d hsm him
  have hsrc : p∈c.source := by
    refine ⟨hp,⟨?_,?_⟩⟩
    · change 0<rotXi a e u; rw [(center_rotation hρ).2]; exact hρ
    · change x∈(polarRaw a' e' hae').source
      rw [polarRaw_source]
      change 0<rotXi a' e' x
      rw [(center_rotation hx).2]; exact hx
  have hdom : c.target⊆warpedDomain bridgeB := by
    intro Y hY
    let q:=c.symm Y
    have hq : q∈c.source := c.map_target hY
    let Z:=bridgeChart₁ q
    have hEq : G (F Z)=Y := c.right_inv hY
    have h0 : Y 0=bridgeR Z := by
      rw [←hEq]
      unfold G
      rw [polarRaw_apply,mkVec3_zero]
      exact flatForward_minorRadius a e Z
    have hR : 0<bridgeR Z := by
      rw [←flatForward_minorRadius a e Z]
      exact Real.sqrt_pos.mpr (flatSource_rho hae' (polarRaw_source a' e' hae' ▸ hq.2.2))
    have hW : bridgeR Z<bridgeWStar := by
      have H : Z∈bridgeOmega1Set := bridgeChart₁_target ▸ bridgeChart₁.map_source hq.1
      exact (show bridgeR Z<bridgeWStar-10 from H).trans (by linarith)
    change 0<bridgeB (Y 0)
    rw [h0]
    exact bridgeB_pos hR hW
  apply local_from_warped hc hsrc bridgeB bridgeS c.open_target subset_rfl (c.map_source hsrc)
  · intro Y hY
    let q:=c.symm Y
    have hq : q∈c.source := c.map_target hY
    rw [gLeft hq.1]
    exact chartPull_comp_eq chart₁_atlas d hq (hsm _ hq.2) _ _
      (fun v w=>(polarNorth_forms hae hae' hq.2.1 hq.2.2 v w).1)
  · intro Y hY
    let q:=c.symm Y
    have hq : q∈c.source := c.map_target hY
    rw [kLeft hq.1]
    exact chartPull_comp_eq chart₁_atlas d hq (hsm _ hq.2) _ _
      (fun v w=>(polarNorth_forms hae hae' hq.2.1 hq.2.2 v w).2)
  · exact warped_constraints contDiff_bridgeB contDiff_bridgeS hdom (fun X _=>deriv_deriv_bridgeB (X 0))

private theorem bridge_local (p : BridgeS) : LocalConstraintAt p := by
  rcases allCharts p with h₁|h₂
  · by_cases hr : bridgeR (bridgeChart₁ p)<1
    · exact local_north_flat h₁ hr
    · exact local_north_polar h₁ (zero_lt_one.trans_le (le_of_not_gt hr))
  · exact local_south h₂

private def bridgeData : VacuumInitialData Vec3 BridgeS :=
  vacuumInitialData3_of_local_charts bridgeMetric bridgeSecondForm bridgeSecond_smooth bridgeSecond_symm bridge_local

private theorem north_metric_match (p : BridgeS) (hp : p∈cTor.source) (v w : TangentSpace I₃ p) :
    bridgeData.metric.form p v w=misner3MetricBilin (cTor p) (mfderiv I₃ I₃ cTor p v) (mfderiv I₃ I₃ cTor p w) := by
  have hG : bridgeMetricForm p=chartPull cTor misner3MetricBilin p := by
    rw [gLeft hp.1]
    apply chartPull_comp_eq chart₁_atlas northRaw hp (northForward_smooth hp.2)
    intro v₁ w₁
    have hu : bridgeChart₁ p∈northSource := hp.2
    rw [(gNorth_small (u:=bridgeChart₁ p) ((northSource_radius hu).le.trans (by norm_num)) v₁ w₁).1,gSouth_apply]
    have hV:=north_differentials hu v₁
    have hW:=north_differentials hu w₁
    change _=misner3MetricBilin (northForward (bridgeChart₁ p))
      (fderiv ℝ northForward (bridgeChart₁ p) v₁) (fderiv ℝ northForward (bridgeChart₁ p) w₁)
    unfold misner3MetricBilin
    simp only [add_apply,ContinuousLinearMap.smulRight_apply,_root_.smul_apply,smul_eq_mul]
    rw [hV.1,hW.1,hV.2.1,hW.2.1,hV.2.2,hW.2.2]
  exact DFunLike.congr_fun (DFunLike.congr_fun hG v) w

private theorem north_second_match (p : BridgeS) (hp : p∈cTor.source) (v w : TangentSpace I₃ p) :
    bridgeData.second p v w=misner3SecondBilin (cTor p) (mfderiv I₃ I₃ cTor p v) (mfderiv I₃ I₃ cTor p w) := by
  have hK : bridgeSecondForm p=chartPull cTor misner3SecondBilin p := by
    rw [kLeft hp.1]
    apply chartPull_comp_eq chart₁_atlas northRaw hp (northForward_smooth hp.2)
    intro v₁ w₁
    have hu : bridgeChart₁ p∈northSource := hp.2
    rw [(gNorth_small (u:=bridgeChart₁ p) ((northSource_radius hu).le.trans (by norm_num)) v₁ w₁).2]
    have hV:=north_differentials hu v₁
    have hW:=north_differentials hu w₁
    change _=misner3SecondBilin (northForward (bridgeChart₁ p))
      (fderiv ℝ northForward (bridgeChart₁ p) v₁) (fderiv ℝ northForward (bridgeChart₁ p) w₁)
    unfold misner3SecondBilin
    simp only [ContinuousLinearMap.smulRight_apply,_root_.smul_apply,smul_eq_mul]
    rw [hV.2.2,hW.2.2]
  exact DFunLike.congr_fun (DFunLike.congr_fun hK v) w

private theorem flatWarp_euclid (Y : Vec3) : warpedBilin (fun _=>1) Y=euclidBilin3 := by
  ext v w
  rw [warpedBilin_apply]
  unfold euclidBilin3
  change _=⟪v,w⟫_ℝ
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_three,star_trivial]
  ring

private theorem flatWarp_kasner (Y : Vec3) : warpedKBilin (fun _=>1) (fun _=>2) Y=flatKasnerBilin3 := by
  ext v w
  rw [warpedKBilin_apply,flatKasnerBilin3_apply]
  ring

private theorem punc_forms (p : BridgeS) (hp : p∈cPunc.source) :
    bridgeMetricForm p=chartPull cPunc (fun _=>euclidBilin3) p ∧
      bridgeSecondForm p=chartPull cPunc (fun _=>flatKasnerBilin3) p := by
  let d:=southFlat.trans (OpenPartialHomeomorph.ofSet punctBall punctBall_open)
  have hp₂ : p∈bridgeChart₂.source := hp.1.1
  have hs : bridgeChart₂ p∈flatSource 1 0 := hp.1.2
  have hp' : p∈(bridgeChart₂.trans d).source := ⟨hp₂,⟨hs,hp.2⟩⟩
  have he : cPunc=bridgeChart₂.trans d := OpenPartialHomeomorph.trans_assoc _ _ _
  have hsm : ContDiffAt ℝ ∞ d (bridgeChart₂ p) := flatForward_smooth (by norm_num) hs
  constructor
  · rw [he,gRight hp₂]
    apply chartPull_comp_eq chart₂_atlas d hp' hsm
    intro v w
    have H:=(flatSouth_forms (c:=1) (s:=0) (by norm_num) hs v w).1
    rw [flatWarp_euclid] at H
    exact H
  · rw [he,kRight hp₂]
    apply chartPull_comp_eq chart₂_atlas d hp' hsm
    intro v w
    have H:=(flatSouth_forms (c:=1) (s:=0) (by norm_num) hs v w).2
    rw [flatWarp_kasner] at H
    exact H

private theorem punc_metric_match (Y : Vec3) (h0 : 0<‖Y‖) (h7 : ‖Y‖<7) :
    chartBilin3 cPunc bridgeData.metric.form Y=euclidBilin3 := by
  have hY : Y∈cPunc.target := cPunc_target.symm ▸ ⟨h0,h7⟩
  have hp := cPunc.map_target hY
  have H := (punc_forms (cPunc.symm Y) hp).1
  have he : chartBilin3 cPunc bridgeData.metric.form Y=chartBilin3 cPunc (chartPull cPunc (fun _=>euclidBilin3)) Y :=
    congrArg (fun L=>L.bilinearComp (mfderiv I₃ I₃ cPunc.symm Y) (mfderiv I₃ I₃ cPunc.symm Y)) H
  exact he.trans (chartPull_bilin_eq cPunc_atlas _ hY)
private theorem punc_second_match (Y : Vec3) (h0 : 0<‖Y‖) (h7 : ‖Y‖<7) :
    chartBilin3 cPunc bridgeData.second Y=flatKasnerBilin3 := by
  have hY : Y∈cPunc.target := cPunc_target.symm ▸ ⟨h0,h7⟩
  have hp := cPunc.map_target hY
  have H := (punc_forms (cPunc.symm Y) hp).2
  have he : chartBilin3 cPunc bridgeData.second Y=chartBilin3 cPunc (chartPull cPunc (fun _=>flatKasnerBilin3)) Y :=
    congrArg (fun L=>L.bilinearComp (mfderiv I₃ I₃ cPunc.symm Y) (mfderiv I₃ I₃ cPunc.symm Y)) H
  exact he.trans (chartPull_bilin_eq cPunc_atlas _ hY)

/-- The punctured compact bridge constructed from the linear warped-product ODE. -/
theorem bridgePackage_nonempty : Nonempty PuncturedBridgePackage3 := by
  let W : PuncturedBridgeSpace3 := {
    S:=BridgeS
    ts:=inferInstance
    t2:=inferInstance
    sc:=inferInstance
    conn:=inferInstance
    ne:=inferInstance
    cs:=inferInstance
    man:=inferInstance }
  refine ⟨{
    space:=W
    π_S1:=πBridge
    hπ_cont:=πBridge_cont
    c_tor:=cTor
    hc_tor_atlas:=cTor_atlas
    hc_tor_tgt:=cTor_target
    hπ_ring:=π_cTor_ring
    K₀:=KCore
    hK₀_compact:=KCore_compact
    hU_sub_K₀:=cTor_sub_core
    c_punc:=cPunc
    hc_punc_atlas:=cPunc_atlas
    hc_punc_tgt:=cPunc_target
    hK₀_disj_punc:=KCore_disj_punc
    isCompact_compl_puncBall:=fun _ hr₀ hr=>compact_compl_small hr₀ hr
    isClosed_puncClosedBall:=fun _ hr₀ hr=>closed_puncClosed hr₀ hr
    D_bridge:=bridgeData
    hD_tor_met:=north_metric_match
    hD_tor_sec:=north_second_match
    hD_punc_met:=punc_metric_match
    hD_punc_sec:=punc_second_match }⟩

end BridgeGeometry

/-- Smooth pure-vacuum compact bridge with the exact Misner and punctured flat-Kasner charts. -/
public def s1s2PuncturedBridge3 : PuncturedBridgePackage3 :=
  Classical.choice BridgeGeometry.bridgePackage_nonempty

end TruthMines.Results.CompactPastVacuumCauchyHorizon
