import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Basic
import TruthMines.BucklingPlateRatio.PlanarMomentSystem

/-!
# Concrete Planar Sobolev Space $H^2_0(\Omega)$ and Integration-by-Parts Foundations

This module builds the self-contained planar calculus and concrete $H^2_0(\Omega)$ functional
analytic foundation required by `papers/buckling-plate-eigenvalue-ratio-bounds/main.tex` for an
arbitrary nonempty bounded open set $\Omega \subseteq \mathbb{R} \times \mathbb{R}$ (with no
boundary regularity assumptions):

* Smoothness, Schwarz symmetry, product rules, compact-support containment, and Fubini + 1D
  Fundamental Theorem of Calculus zero-integral identities for planar partial derivatives.
* Smooth compactly supported test space `SmoothCompactSupport Ω` ($C^\infty_c(\Omega)$) and its
  $L^2(\Omega)^6$ 2-jet closure `H2Zero Ω : Submodule ℝ (JetL2 Ω)` inside the complete real
  Hilbert space `JetL2 Ω`.
* Nonemptiness of `H2Zero Ω` on any nonempty open planar domain via `ContDiffBump`.
* Norm equivalence and strict positivity of the biharmonic form $a_\Omega$ and denominator forms
  $b_{\mathrm{B}}, b_{\mathrm{P}}$ on `H2Zero Ω` (Lemma 2.1 of `main.tex`).
* Continuous bounded-function multipliers `mulContLp` on $L^2(\Omega)$ for bounded $\Omega$.
-/

set_option autoImplicit false

namespace TruthMines.BucklingPlateRatio

open MeasureTheory
open scoped RealInnerProductSpace

/-- Smoothness order $C^\infty$ (`((⊤ : ℕ∞) : WithTop ℕ∞)`, distinct from real-analytic `⊤`). -/
abbrev smoothOrder : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem smoothOrder_add_one_le : smoothOrder + 1 ≤ smoothOrder := by
  change (((⊤ : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  simp

theorem smoothOrder_ne_zero : smoothOrder ≠ 0 := by
  simp [smoothOrder]

theorem minSmoothness_two_le_smoothOrder : minSmoothness ℝ 2 ≤ smoothOrder := by
  simp [smoothOrder]

/-! ### Planar partial derivatives `dx`, `dy`, Schwarz symmetry, and compact support -/

/-- First partial derivative $\partial_x f(z) = Df(z)(1, 0)$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def dx (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z (1, 0)

/-- First partial derivative $\partial_y f(z) = Df(z)(0, 1)$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def dy (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ f z (0, 1)

/-- Concrete partial derivative operator $\partial^\beta$ for `β : DerivOrder`. -/
noncomputable def rawDeriv : DerivOrder → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | .u => fun f => f
  | .ux => dx
  | .uy => dy
  | .uxx => fun f => dx (dx f)
  | .uxy => fun f => dy (dx f)
  | .uyy => fun f => dy (dy f)

theorem contDiff_dx {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (dx f) :=
  (hf.fderiv_right (m := smoothOrder) smoothOrder_add_one_le).clm_apply contDiff_const

theorem contDiff_dy {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (dy f) :=
  (hf.fderiv_right (m := smoothOrder) smoothOrder_add_one_le).clm_apply contDiff_const

theorem contDiff_rawDeriv (β : DerivOrder) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    ContDiff ℝ smoothOrder (rawDeriv β f) := by
  cases β with
  | u => exact hf
  | ux => exact contDiff_dx hf
  | uy => exact contDiff_dy hf
  | uxx => exact contDiff_dx (contDiff_dx hf)
  | uxy => exact contDiff_dy (contDiff_dx hf)
  | uyy => exact contDiff_dy (contDiff_dy hf)

theorem differentiable_of_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    Differentiable ℝ f :=
  hf.differentiable smoothOrder_ne_zero

theorem dx_zero : dx (0 : ℝ × ℝ → ℝ) = 0 := by
  funext z; simp [dx]

theorem dy_zero : dy (0 : ℝ × ℝ → ℝ) = 0 := by
  funext z; simp [dy]

theorem rawDeriv_zero (β : DerivOrder) : rawDeriv β (0 : ℝ × ℝ → ℝ) = 0 := by
  cases β <;> simp [rawDeriv, dx_zero, dy_zero]

theorem dx_add {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dx (fun z => f z + g z) = fun z => dx f z + dx g z := by
  funext z
  change fderiv ℝ (f + g) z (1, 0) = _
  rw [fderiv_add (hf z) (hg z)]
  rfl

theorem dy_add {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dy (fun z => f z + g z) = fun z => dy f z + dy g z := by
  funext z
  change fderiv ℝ (f + g) z (0, 1) = _
  rw [fderiv_add (hf z) (hg z)]
  rfl

theorem rawDeriv_add (β : DerivOrder) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g) :
    rawDeriv β (f + g) = rawDeriv β f + rawDeriv β g := by
  have hdf := differentiable_of_smooth hf
  have hdg := differentiable_of_smooth hg
  have hdfx := differentiable_of_smooth (contDiff_dx hf)
  have hdgx := differentiable_of_smooth (contDiff_dx hg)
  have hdfy := differentiable_of_smooth (contDiff_dy hf)
  have hdgy := differentiable_of_smooth (contDiff_dy hg)
  cases β with
  | u => rfl
  | ux => exact dx_add hdf hdg
  | uy => exact dy_add hdf hdg
  | uxx =>
    change dx (dx (fun z => f z + g z)) = _
    rw [dx_add hdf hdg, dx_add hdfx hdgx]; rfl
  | uxy =>
    change dy (dx (fun z => f z + g z)) = _
    rw [dx_add hdf hdg, dy_add hdfx hdgx]; rfl
  | uyy =>
    change dy (dy (fun z => f z + g z)) = _
    rw [dy_add hdf hdg, dy_add hdfy hdgy]; rfl

theorem dx_const_smul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    dx (c • f) = c • dx f := by
  funext z
  simp [dx, fderiv_const_smul (hf z)]

theorem dy_const_smul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    dy (c • f) = c • dy f := by
  funext z
  simp [dy, fderiv_const_smul (hf z)]

theorem dx_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    dx (fun z => c * f z) = fun z => c * dx f z :=
  dx_const_smul c hf

theorem dy_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) :
    dy (fun z => c * f z) = fun z => c * dy f z :=
  dy_const_smul c hf

theorem rawDeriv_smul (β : DerivOrder) (c : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    rawDeriv β (c • f) = c • rawDeriv β f := by
  have hdf := differentiable_of_smooth hf
  have hdfx := differentiable_of_smooth (contDiff_dx hf)
  have hdfy := differentiable_of_smooth (contDiff_dy hf)
  cases β with
  | u => rfl
  | ux => exact dx_const_smul c hdf
  | uy => exact dy_const_smul c hdf
  | uxx => simp only [rawDeriv, dx_const_smul c hdf, dx_const_smul c hdfx]
  | uxy => simp only [rawDeriv, dx_const_smul c hdf, dy_const_smul c hdfx]
  | uyy => simp only [rawDeriv, dy_const_smul c hdf, dy_const_smul c hdfy]

theorem dx_sub {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dx (fun z => f z - g z) = fun z => dx f z - dx g z := by
  funext z
  change fderiv ℝ (f - g) z (1, 0) = _
  rw [fderiv_sub (hf z) (hg z)]
  rfl

theorem dy_sub {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dy (fun z => f z - g z) = fun z => dy f z - dy g z := by
  funext z
  change fderiv ℝ (f - g) z (0, 1) = _
  rw [fderiv_sub (hf z) (hg z)]
  rfl

theorem dx_const (c : ℝ) : dx (fun _ : ℝ × ℝ => c) = fun _ => 0 := by
  funext z; simp [dx]

theorem dy_const (c : ℝ) : dy (fun _ : ℝ × ℝ => c) = fun _ => 0 := by
  funext z; simp [dy]

theorem dx_fst : dx (fun z : ℝ × ℝ => z.1) = fun _ => 1 := by
  funext z
  have h : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  simp [dx, h.fderiv]

theorem dy_fst : dy (fun z : ℝ × ℝ => z.1) = fun _ => 0 := by
  funext z
  have h : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  simp [dy, h.fderiv]

theorem dx_snd : dx (fun z : ℝ × ℝ => z.2) = fun _ => 0 := by
  funext z
  have h : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  simp [dx, h.fderiv]

theorem dy_snd : dy (fun z : ℝ × ℝ => z.2) = fun _ => 1 := by
  funext z
  have h : HasFDerivAt (fun w : ℝ × ℝ => w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  simp [dy, h.fderiv]

theorem dx_mul {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℝ × ℝ) :
    dx (fun w => f w * g w) z = dx f z * g z + f z * dx g z := by
  change fderiv ℝ (f * g) z (1, 0) = _
  rw [fderiv_mul (hf z) (hg z)]
  simp only [add_apply, smul_apply, smul_eq_mul, dx]
  ring

theorem dy_mul {f g : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℝ × ℝ) :
    dy (fun w => f w * g w) z = dy f z * g z + f z * dy g z := by
  change fderiv ℝ (f * g) z (0, 1) = _
  rw [fderiv_mul (hf z) (hg z)]
  simp only [add_apply, smul_apply, smul_eq_mul, dy]
  ring

/-- Schwarz symmetry of mixed second partial derivatives for $C^\infty$ planar functions. -/
theorem dx_dy_eq_dy_dx {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    dx (dy f) = dy (dx f) := by
  funext z
  have hdiff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := smoothOrder) smoothOrder_add_one_le).differentiable smoothOrder_ne_zero
  let evalY : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let evalX : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have h1 : HasFDerivAt (dy f) (evalY.comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    evalY.hasFDerivAt.comp z (hdiff z).hasFDerivAt
  have h2 : HasFDerivAt (dx f) (evalX.comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    evalX.hasFDerivAt.comp z (hdiff z).hasFDerivAt
  dsimp only [dx, dy]
  rw [h1.fderiv, h2.fderiv]
  exact hf.contDiffAt.isSymmSndFDerivAt minSmoothness_two_le_smoothOrder (1, 0) (0, 1)

theorem hasDerivAt_slice_x {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t => f (t, y)) (dx f (x, y)) x := by
  have hg : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hf (x, y)).hasFDerivAt.comp_hasDerivAt x hg

theorem hasDerivAt_slice_y {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t => f (x, t)) (dy f (x, y)) y := by
  have hg : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (hf (x, y)).hasFDerivAt.comp_hasDerivAt y hg

theorem apply_eq_zero_of_nmem_tsupport {α : Type*} [TopologicalSpace α] {f : α → ℝ} {x : α}
    (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra hne
  exact hx (subset_tsupport f hne)

theorem tsupport_mul_left_subset (f g : ℝ × ℝ → ℝ) :
    tsupport (fun z => f z * g z) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  exact subset_tsupport f (left_ne_zero_of_mul hz)

theorem tsupport_mul_right_subset (f g : ℝ × ℝ → ℝ) :
    tsupport (fun z => f z * g z) ⊆ tsupport g := by
  refine closure_minimal ?_ (isClosed_tsupport g)
  intro z hz
  exact subset_tsupport g (right_ne_zero_of_mul hz)

theorem fderiv_eq_zero_outside_tsupport {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hz : z ∉ tsupport f) :
    fderiv ℝ f z = 0 := by
  have hev : f =ᶠ[nhds z] (0 : ℝ × ℝ → ℝ) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hz, ?_⟩
    intro w hw
    exact apply_eq_zero_of_nmem_tsupport hw
  have h0 : HasFDerivAt f (0 : (ℝ × ℝ) →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
  exact h0.fderiv

theorem tsupport_dx_subset (f : ℝ × ℝ → ℝ) : tsupport (dx f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  by_contra hnot
  apply hz
  simp [dx, fderiv_eq_zero_outside_tsupport hnot]

theorem tsupport_dy_subset (f : ℝ × ℝ → ℝ) : tsupport (dy f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  by_contra hnot
  apply hz
  simp [dy, fderiv_eq_zero_outside_tsupport hnot]

theorem tsupport_rawDeriv_subset (β : DerivOrder) (f : ℝ × ℝ → ℝ) :
    tsupport (rawDeriv β f) ⊆ tsupport f := by
  cases β with
  | u => exact Set.Subset.rfl
  | ux => exact tsupport_dx_subset f
  | uy => exact tsupport_dy_subset f
  | uxx => exact (tsupport_dx_subset _).trans (tsupport_dx_subset f)
  | uxy => exact (tsupport_dy_subset _).trans (tsupport_dx_subset f)
  | uyy => exact (tsupport_dy_subset _).trans (tsupport_dy_subset f)

theorem hasCompactSupport_dx {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (dx f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport (dx f)).trans (tsupport_dx_subset f))

theorem hasCompactSupport_dy {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (dy f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport (dy f)).trans (tsupport_dy_subset f))

theorem hasCompactSupport_rawDeriv (β : DerivOrder) {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (rawDeriv β f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport (rawDeriv β f)).trans (tsupport_rawDeriv_subset β f))

/-! ### 1D Cauchy–Schwarz and Fubini + 1D FTC compact-support zero-integral identities -/

/-- Elementary 1D Cauchy–Schwarz inequality on `[a, b]` proved directly from nonnegativity of
`∫ t in a..b, (g t - mean)^2`. -/
theorem sq_intervalIntegral_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set I1 := ∫ t in a..b, g t
    set I2 := ∫ t in a..b, g t ^ 2
    set len := b - a
    have hlen : 0 < len := sub_pos.mpr hlt
    let c : ℝ := I1 / len
    have hnonneg : 0 ≤ ∫ t in a..b, (g t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have hgi1 : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
    have hgi2 : IntervalIntegrable (fun t => g t ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable a b
    have hgc : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume a b :=
      intervalIntegrable_const
    have hsub1 : IntervalIntegrable (fun t => g t ^ 2 - 2 * c * g t) volume a b :=
      hgi2.sub (hgi1.const_mul (2 * c))
    have hexp : (fun t => (g t - c) ^ 2) = fun t => (g t ^ 2 - 2 * c * g t) + c ^ 2 := by
      funext t; ring
    rw [hexp, intervalIntegral.integral_add hsub1 hgc,
      intervalIntegral.integral_sub hgi2 (hgi1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul] at hnonneg
    change 0 ≤ I2 - 2 * c * I1 + len * c ^ 2 at hnonneg
    have hid : len * (I2 - 2 * c * I1 + len * c ^ 2) = len * I2 - I1 ^ 2 := by
      dsimp only [c]
      field_simp [ne_of_gt hlen]
      ring
    have hmul : 0 ≤ len * (I2 - 2 * c * I1 + len * c ^ 2) :=
      mul_nonneg (le_of_lt hlen) hnonneg
    rw [hid] at hmul
    linarith

theorem norm_prod_bounds {z : ℝ × ℝ} {R : ℝ} (hz : z ∈ Metric.ball (0 : ℝ × ℝ) R) :
    |z.1| < R ∧ |z.2| < R := by
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hz
  simp only [Real.norm_eq_abs, max_lt_iff] at hz
  exact hz

theorem integral_real_eq_intervalIntegral_of_vanish {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ}
    (hvan : ∀ t : ℝ, R ≤ |t| → g t = 0) :
    (∫ t : ℝ, g t) = ∫ t in (-R)..R, g t := by
  have hcompl : ∀ t ∉ Set.Ioc (-R) R, g t = 0 := by
    intro t ht
    apply hvan t
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h1 | h2
    · exact le_trans (by linarith) (neg_le_abs t)
    · exact le_trans (le_of_lt h2) (le_abs_self t)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    intervalIntegral.integral_of_le (by linarith)]

theorem integral_dx_eq_zero {Ψ : ℝ × ℝ → ℝ}
    (hΨ : ContDiff ℝ smoothOrder Ψ) (hcomp : HasCompactSupport Ψ) :
    (∫ z : ℝ × ℝ, dx Ψ z) = 0 := by
  obtain ⟨R, hRpos, hball⟩ := hcomp.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  have hvanΨ : ∀ x y : ℝ, R ≤ |x| → Ψ (x, y) = 0 := by
    intro x y hx
    apply apply_eq_zero_of_nmem_tsupport
    intro hmem
    have hb := norm_prod_bounds (hball hmem)
    linarith [hb.1]
  have hvandx : ∀ x y : ℝ, R ≤ |x| → dx Ψ (x, y) = 0 := by
    intro x y hx
    apply apply_eq_zero_of_nmem_tsupport
    intro hmem
    have hb := norm_prod_bounds (hball (tsupport_dx_subset Ψ hmem))
    linarith [hb.1]
  have hint : Integrable (dx Ψ) (volume : Measure (ℝ × ℝ)) :=
    (contDiff_dx hΨ).continuous.integrable_of_hasCompactSupport (hasCompactSupport_dx hcomp)
  rw [Measure.volume_eq_prod ℝ ℝ] at hint ⊢
  rw [integral_prod_symm (dx Ψ) hint]
  have hslice : ∀ y : ℝ, (∫ x : ℝ, dx Ψ (x, y)) = 0 := by
    intro y
    rw [integral_real_eq_intervalIntegral_of_vanish (le_of_lt hRpos) (fun x hx => hvandx x y hx)]
    have hcont : Continuous (fun x : ℝ => dx Ψ (x, y)) :=
      (contDiff_dx hΨ).continuous.comp (continuous_id.prodMk continuous_const)
    have hderiv : ∀ x ∈ Set.uIcc (-R) R,
        HasDerivAt (fun t => Ψ (t, y)) (dx Ψ (x, y)) x :=
      fun x _ => hasDerivAt_slice_x (differentiable_of_smooth hΨ) x y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-R) R)]
    have hR1 : Ψ (R, y) = 0 := hvanΨ R y (by rw [abs_of_pos hRpos])
    have hR2 : Ψ (-R, y) = 0 := hvanΨ (-R, y).1 y (by rw [abs_neg, abs_of_pos hRpos])
    rw [hR1]
    change 0 - Ψ (-R, y) = 0
    rw [hvanΨ (-R) y (by rw [abs_neg, abs_of_pos hRpos]), sub_self]
  simp [hslice]

theorem integral_dy_eq_zero {Ψ : ℝ × ℝ → ℝ}
    (hΨ : ContDiff ℝ smoothOrder Ψ) (hcomp : HasCompactSupport Ψ) :
    (∫ z : ℝ × ℝ, dy Ψ z) = 0 := by
  obtain ⟨R, hRpos, hball⟩ := hcomp.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  have hvanΨ : ∀ x y : ℝ, R ≤ |y| → Ψ (x, y) = 0 := by
    intro x y hy
    apply apply_eq_zero_of_nmem_tsupport
    intro hmem
    have hb := norm_prod_bounds (hball hmem)
    linarith [hb.2]
  have hvandy : ∀ x y : ℝ, R ≤ |y| → dy Ψ (x, y) = 0 := by
    intro x y hy
    apply apply_eq_zero_of_nmem_tsupport
    intro hmem
    have hb := norm_prod_bounds (hball (tsupport_dy_subset Ψ hmem))
    linarith [hb.2]
  have hint : Integrable (dy Ψ) (volume : Measure (ℝ × ℝ)) :=
    (contDiff_dy hΨ).continuous.integrable_of_hasCompactSupport (hasCompactSupport_dy hcomp)
  rw [Measure.volume_eq_prod ℝ ℝ] at hint ⊢
  rw [integral_prod (dy Ψ) hint]
  have hslice : ∀ x : ℝ, (∫ y : ℝ, dy Ψ (x, y)) = 0 := by
    intro x
    rw [integral_real_eq_intervalIntegral_of_vanish (le_of_lt hRpos) (fun y hy => hvandy x y hy)]
    have hcont : Continuous (fun y : ℝ => dy Ψ (x, y)) :=
      (contDiff_dy hΨ).continuous.comp (continuous_const.prodMk continuous_id)
    have hderiv : ∀ y ∈ Set.uIcc (-R) R,
        HasDerivAt (fun t => Ψ (x, t)) (dy Ψ (x, y)) y :=
      fun y _ => hasDerivAt_slice_y (differentiable_of_smooth hΨ) x y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-R) R)]
    have hR1 : Ψ (x, R) = 0 := hvanΨ x R (by rw [abs_of_pos hRpos])
    have hR2 : Ψ (x, -R) = 0 := hvanΨ x (-R) (by rw [abs_neg, abs_of_pos hRpos])
    rw [hR1, hR2, sub_self]
  simp [hslice]

theorem setIntegral_eq_global_of_tsupport_subset {Ω : Set (ℝ × ℝ)} {Ψ : ℝ × ℝ → ℝ}
    (hsub : tsupport Ψ ⊆ Ω) :
    (∫ z in Ω, Ψ z) = ∫ z : ℝ × ℝ, Ψ z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  exact apply_eq_zero_of_nmem_tsupport (fun hmem => hz (hsub hmem))

theorem setIntegral_dx_eq_zero {Ω : Set (ℝ × ℝ)} {Ψ : ℝ × ℝ → ℝ}
    (hΨ : ContDiff ℝ smoothOrder Ψ) (hcomp : HasCompactSupport Ψ) (hsub : tsupport Ψ ⊆ Ω) :
    (∫ z in Ω, dx Ψ z) = 0 := by
  rw [setIntegral_eq_global_of_tsupport_subset ((tsupport_dx_subset Ψ).trans hsub)]
  exact integral_dx_eq_zero hΨ hcomp

theorem setIntegral_dy_eq_zero {Ω : Set (ℝ × ℝ)} {Ψ : ℝ × ℝ → ℝ}
    (hΨ : ContDiff ℝ smoothOrder Ψ) (hcomp : HasCompactSupport Ψ) (hsub : tsupport Ψ ⊆ Ω) :
    (∫ z in Ω, dy Ψ z) = 0 := by
  rw [setIntegral_eq_global_of_tsupport_subset ((tsupport_dy_subset Ψ).trans hsub)]
  exact integral_dy_eq_zero hΨ hcomp

/-! ### Test space `SmoothCompactSupport Ω` ($C^\infty_c(\Omega)$), `JetL2 Ω`, and `H2Zero Ω` -/

/-- Smooth test function $\varphi \in C^\infty_c(\Omega)$ whose closed support lies inside $\Omega$. -/
structure SmoothCompactSupport (Ω : Set (ℝ × ℝ)) where
  toFun : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ smoothOrder toFun
  compactSupport : HasCompactSupport toFun
  tsupport_subset : tsupport toFun ⊆ Ω

namespace SmoothCompactSupport

def zero (Ω : Set (ℝ × ℝ)) : SmoothCompactSupport Ω where
  toFun := 0
  smooth := contDiff_const
  compactSupport := HasCompactSupport.zero
  tsupport_subset := by simp

def add {Ω : Set (ℝ × ℝ)} (φ ψ : SmoothCompactSupport Ω) : SmoothCompactSupport Ω where
  toFun := φ.toFun + ψ.toFun
  smooth := φ.smooth.add ψ.smooth
  compactSupport := φ.compactSupport.add ψ.compactSupport
  tsupport_subset := (tsupport_add φ.toFun ψ.toFun).trans (Set.union_subset φ.tsupport_subset ψ.tsupport_subset)

def smul {Ω : Set (ℝ × ℝ)} (c : ℝ) (φ : SmoothCompactSupport Ω) : SmoothCompactSupport Ω where
  toFun := c • φ.toFun
  smooth := contDiff_const.smul φ.smooth
  compactSupport := φ.compactSupport.smul_left
  tsupport_subset := (tsupport_smul_subset_right (fun _ : ℝ × ℝ => c) φ.toFun).trans φ.tsupport_subset

/-- Apply $\partial_x$ to $\varphi \in C^\infty_c(\Omega)$, staying in $C^\infty_c(\Omega)$. -/
noncomputable def derivX {Ω : Set (ℝ × ℝ)} (φ : SmoothCompactSupport Ω) : SmoothCompactSupport Ω where
  toFun := dx φ.toFun
  smooth := contDiff_dx φ.smooth
  compactSupport := hasCompactSupport_dx φ.compactSupport
  tsupport_subset := (tsupport_dx_subset φ.toFun).trans φ.tsupport_subset

/-- Apply $\partial_y$ to $\varphi \in C^\infty_c(\Omega)$, staying in $C^\infty_c(\Omega)$. -/
noncomputable def derivY {Ω : Set (ℝ × ℝ)} (φ : SmoothCompactSupport Ω) : SmoothCompactSupport Ω where
  toFun := dy φ.toFun
  smooth := contDiff_dy φ.smooth
  compactSupport := hasCompactSupport_dy φ.compactSupport
  tsupport_subset := (tsupport_dy_subset φ.toFun).trans φ.tsupport_subset

/-- Multiply $\varphi \in C^\infty_c(\Omega)$ by any smooth function $w \in C^\infty(\mathbb{R}^2)$. -/
def mulSmooth {Ω : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ smoothOrder w)
    (φ : SmoothCompactSupport Ω) : SmoothCompactSupport Ω where
  toFun := fun z => w z * φ.toFun z
  smooth := hw.mul φ.smooth
  compactSupport := φ.compactSupport.mul_left
  tsupport_subset := (tsupport_mul_right_subset w φ.toFun).trans φ.tsupport_subset

theorem memLp_rawDeriv {Ω : Set (ℝ × ℝ)} (φ : SmoothCompactSupport Ω) (β : DerivOrder) :
    MemLp (rawDeriv β φ.toFun) 2 (volume.restrict Ω) :=
  ((contDiff_rawDeriv β φ.smooth).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_rawDeriv β φ.compactSupport)).restrict Ω

end SmoothCompactSupport

instance : Fintype DerivOrder where
  elems := {.u, .ux, .uy, .uxx, .uxy, .uyy}
  complete := fun x => by cases x <;> decide

/-- Ambient complete real Hilbert space $L^2(\Omega)^6$ of 2-jets on $\Omega$. -/
abbrev JetL2 (Ω : Set (ℝ × ℝ)) : Type :=
  PiLp 2 (fun _ : DerivOrder => Lp ℝ 2 (volume.restrict Ω))

/-- Map $\varphi \in C^\infty_c(\Omega)$ to its concrete 2-jet in `JetL2 Ω`. -/
noncomputable def smoothJetLp (Ω : Set (ℝ × ℝ)) (φ : SmoothCompactSupport Ω) : JetL2 Ω :=
  WithLp.toLp 2 (fun β : DerivOrder => (φ.memLp_rawDeriv β).toLp (rawDeriv β φ.toFun))

theorem smoothJetLp_apply (Ω : Set (ℝ × ℝ)) (φ : SmoothCompactSupport Ω) (β : DerivOrder) :
    (smoothJetLp Ω φ).ofLp β = (φ.memLp_rawDeriv β).toLp (rawDeriv β φ.toFun) :=
  rfl

theorem smoothJetLp_zero (Ω : Set (ℝ × ℝ)) :
    smoothJetLp Ω (SmoothCompactSupport.zero Ω) = 0 := by
  apply PiLp.ext
  intro β
  rw [PiLp.zero_apply, smoothJetLp_apply, Lp.ext_iff]
  filter_upwards [((SmoothCompactSupport.zero Ω).memLp_rawDeriv β).coeFn_toLp,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz1 hz2
  rw [hz1, hz2]
  change rawDeriv β (0 : ℝ × ℝ → ℝ) z = 0
  rw [rawDeriv_zero]; rfl

theorem smoothJetLp_add (Ω : Set (ℝ × ℝ)) (φ ψ : SmoothCompactSupport Ω) :
    smoothJetLp Ω (φ.add ψ) = smoothJetLp Ω φ + smoothJetLp Ω ψ := by
  apply PiLp.ext
  intro β
  rw [PiLp.add_apply, smoothJetLp_apply, smoothJetLp_apply, smoothJetLp_apply,
    ← MemLp.toLp_add (φ.memLp_rawDeriv β) (ψ.memLp_rawDeriv β)]
  apply MemLp.toLp_congr
  filter_upwards with z
  change rawDeriv β (φ.toFun + ψ.toFun) z = _
  rw [rawDeriv_add β φ.smooth ψ.smooth]

theorem smoothJetLp_smul (Ω : Set (ℝ × ℝ)) (c : ℝ) (φ : SmoothCompactSupport Ω) :
    smoothJetLp Ω (φ.smul c) = c • smoothJetLp Ω φ := by
  apply PiLp.ext
  intro β
  rw [PiLp.smul_apply, smoothJetLp_apply, smoothJetLp_apply,
    ← MemLp.toLp_const_smul c (φ.memLp_rawDeriv β)]
  apply MemLp.toLp_congr
  filter_upwards with z
  change rawDeriv β (c • φ.toFun) z = _
  rw [rawDeriv_smul β c φ.smooth]

/-- Dense linear subspace of smooth compactly supported 2-jets inside `JetL2 Ω`. -/
noncomputable def smoothJetSubmodule (Ω : Set (ℝ × ℝ)) : Submodule ℝ (JetL2 Ω) where
  carrier := Set.range (smoothJetLp Ω)
  zero_mem' := ⟨SmoothCompactSupport.zero Ω, smoothJetLp_zero Ω⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ.add ψ, smoothJetLp_add Ω φ ψ⟩
  smul_mem' := by
    rintro c _ ⟨φ, rfl⟩
    exact ⟨φ.smul c, smoothJetLp_smul Ω c φ⟩

/-- The Sobolev space $H^2_0(\Omega) := \overline{C^\infty_c(\Omega)}^{\|\cdot\|_{H^2(\Omega)}}$,
realized directly as the topological closure of `smoothJetSubmodule Ω` inside `JetL2 Ω`. -/
noncomputable def H2Zero (Ω : Set (ℝ × ℝ)) : Submodule ℝ (JetL2 Ω) :=
  (smoothJetSubmodule Ω).topologicalClosure

noncomputable instance (Ω : Set (ℝ × ℝ)) : CompleteSpace ↥(H2Zero Ω) :=
  (Submodule.isClosed_topologicalClosure (smoothJetSubmodule Ω)).completeSpace_coe

theorem smoothJetLp_mem_h2Zero (Ω : Set (ℝ × ℝ)) (φ : SmoothCompactSupport Ω) :
    smoothJetLp Ω φ ∈ H2Zero Ω :=
  Submodule.le_topologicalClosure (smoothJetSubmodule Ω) ⟨φ, rfl⟩

/-- Any two continuous maps on `JetL2 Ω` into a Hausdorff space that agree on smooth test 2-jets
agree on all of `H2Zero Ω`. -/
theorem h2Zero_eq_of_smooth {Ω : Set (ℝ × ℝ)} {E : Type*} [TopologicalSpace E] [T2Space E]
    {F G : JetL2 Ω → E} (hF : Continuous F) (hG : Continuous G)
    (hsmooth : ∀ φ : SmoothCompactSupport Ω, F (smoothJetLp Ω φ) = G (smoothJetLp Ω φ)) :
    ∀ u : H2Zero Ω, F u.1 = G u.1 := by
  intro ⟨u, hu⟩
  have hsub : (H2Zero Ω : Set (JetL2 Ω)) ⊆ {x | F x = G x} := by
    apply closure_minimal _ (isClosed_eq hF hG)
    rintro _ ⟨φ, rfl⟩
    exact hsmooth φ
  exact hsub hu

/-- Any continuous real inequality on `JetL2 Ω` that holds on smooth test 2-jets holds on all of
`H2Zero Ω`. -/
theorem h2Zero_le_of_smooth {Ω : Set (ℝ × ℝ)} {F G : JetL2 Ω → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hsmooth : ∀ φ : SmoothCompactSupport Ω, F (smoothJetLp Ω φ) ≤ G (smoothJetLp Ω φ)) :
    ∀ u : H2Zero Ω, F u.1 ≤ G u.1 := by
  intro ⟨u, hu⟩
  have hsub : (H2Zero Ω : Set (JetL2 Ω)) ⊆ {x | F x ≤ G x} := by
    apply closure_minimal _ (isClosed_le hF hG)
    rintro _ ⟨φ, rfl⟩
    exact hsmooth φ
  exact hsub hu

/-- Every nonempty open set $\Omega \subseteq \mathbb{R} \times \mathbb{R}$ admits a smooth bump
function $\varphi \in C^\infty_c(\Omega)$ with $\int_\Omega \varphi^2 > 0$, hence a nonzero element
of `H2Zero Ω`. -/
theorem exists_nonzero_h2Zero {Ω : Set (ℝ × ℝ)} (hopen : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : H2Zero Ω, u ≠ 0 := by
  rcases hne with ⟨z0, hz0⟩
  obtain ⟨R, hRpos, hball⟩ := Metric.isOpen_iff.mp hopen z0 hz0
  let bump : ContDiffBump z0 :=
    { rIn := R / 4
      rOut := R / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have htsup_closed : tsupport (bump : ℝ × ℝ → ℝ) ⊆ Metric.closedBall z0 (R / 2) := by
    rw [tsupport, ContDiffBump.support_eq]
    exact Metric.closure_ball_subset_closedBall
  have hclosed_ball : Metric.closedBall z0 (R / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let φ : SmoothCompactSupport Ω :=
    { toFun := bump
      smooth := bump.contDiff (n := (⊤ : ℕ∞))
      compactSupport := bump.hasCompactSupport
      tsupport_subset := htsup_closed.trans hclosed_ball }
  refine ⟨⟨smoothJetLp Ω φ, smoothJetLp_mem_h2Zero Ω φ⟩, ?_⟩
  intro hzero
  have hjet0 : smoothJetLp Ω φ = 0 := Subtype.ext_iff.mp hzero
  have hu0 : (smoothJetLp Ω φ).ofLp .u = 0 := by rw [hjet0, PiLp.zero_apply]
  have hae0 : ∀ᵐ z ∂(volume.restrict Ω), φ.toFun z = 0 := by
    have h1 := (φ.memLp_rawDeriv .u).coeFn_toLp
    rw [← smoothJetLp_apply, hu0] at h1
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with z hz1 hz2
    exact hz1.symm.trans hz2
  have hsmall_sub : Metric.ball z0 (R / 4) ⊆ Ω :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hclosed_ball
  have hone : ∀ z ∈ Metric.ball z0 (R / 4), φ.toFun z = 1 :=
    fun z hz => bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have hmeas_zero : (volume.restrict Ω) (Metric.ball z0 (R / 4)) = 0 := by
    refine measure_mono_null ?_ hae0
    intro z hz
    change ¬(φ.toFun z = 0)
    rw [hone z hz]
    norm_num
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_self_of_subset_left hsmall_sub] at hmeas_zero
  exact absurd hmeas_zero (ne_of_gt (Metric.measure_ball_pos volume z0 (by linarith)))

/-! ### Bilinear forms `aFormJet`, `bFormJet`, `aFormH2`, `bFormH2` and Lemma 2.1 (`lem:norm`) -/

/-- Biharmonic bilinear form $a_\Omega(f, g) = \langle f_{xx} + f_{yy}, g_{xx} + g_{yy}\rangle_{L^2(\Omega)}$. -/
noncomputable def aFormJet (Ω : Set (ℝ × ℝ)) (f g : JetL2 Ω) : ℝ :=
  ⟪f.ofLp .uxx + f.ofLp .uyy, g.ofLp .uxx + g.ofLp .uyy⟫

/-- Denominator bilinear form $b_\Omega(f, g)$ (`∫ ∇f · ∇g` for `.buckling`, `∫ f g` for `.plate`). -/
noncomputable def bFormJet (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f g : JetL2 Ω) : ℝ :=
  match kind with
  | .buckling => ⟪f.ofLp .ux, g.ofLp .ux⟫ + ⟪f.ofLp .uy, g.ofLp .uy⟫
  | .plate => ⟪f.ofLp .u, g.ofLp .u⟫

/-- Biharmonic bilinear form restricted to $H^2_0(\Omega)$. -/
noncomputable def aFormH2 (Ω : Set (ℝ × ℝ)) (f g : H2Zero Ω) : ℝ :=
  aFormJet Ω f.1 g.1

/-- Denominator bilinear form restricted to $H^2_0(\Omega)$. -/
noncomputable def bFormH2 (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f g : H2Zero Ω) : ℝ :=
  bFormJet Ω kind f.1 g.1

theorem continuous_ofLp_apply (Ω : Set (ℝ × ℝ)) (β : DerivOrder) :
    Continuous (fun f : JetL2 Ω => f.ofLp β) :=
  PiLp.continuous_apply 2 (fun _ : DerivOrder => Lp ℝ 2 (volume.restrict Ω)) β

theorem continuous_aFormJet_diag (Ω : Set (ℝ × ℝ)) :
    Continuous (fun f : JetL2 Ω => aFormJet Ω f f) := by
  unfold aFormJet
  have hlap : Continuous (fun f : JetL2 Ω => f.ofLp .uxx + f.ofLp .uyy) :=
    (continuous_ofLp_apply Ω .uxx).add (continuous_ofLp_apply Ω .uyy)
  exact continuous_inner.comp (hlap.prodMk hlap)

theorem continuous_bFormJet_diag (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) :
    Continuous (fun f : JetL2 Ω => bFormJet Ω kind f f) := by
  cases kind with
  | buckling =>
    unfold bFormJet
    exact (continuous_inner.comp ((continuous_ofLp_apply Ω .ux).prodMk (continuous_ofLp_apply Ω .ux))).add
      (continuous_inner.comp ((continuous_ofLp_apply Ω .uy).prodMk (continuous_ofLp_apply Ω .uy)))
  | plate =>
    unfold bFormJet
    exact continuous_inner.comp ((continuous_ofLp_apply Ω .u).prodMk (continuous_ofLp_apply Ω .u))

theorem aFormJet_symm (Ω : Set (ℝ × ℝ)) (f g : JetL2 Ω) :
    aFormJet Ω f g = aFormJet Ω g f :=
  real_inner_comm _ _

theorem bFormJet_symm (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f g : JetL2 Ω) :
    bFormJet Ω kind f g = bFormJet Ω kind g f := by
  cases kind with
  | buckling => simp [bFormJet, real_inner_comm]
  | plate => exact real_inner_comm _ _

theorem aFormJet_self_nonneg (Ω : Set (ℝ × ℝ)) (f : JetL2 Ω) :
    0 ≤ aFormJet Ω f f :=
  real_inner_self_nonneg

theorem bFormJet_self_nonneg (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f : JetL2 Ω) :
    0 ≤ bFormJet Ω kind f f := by
  cases kind with
  | buckling => exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  | plate => exact real_inner_self_nonneg

theorem aFormJet_add_left (Ω : Set (ℝ × ℝ)) (f1 f2 g : JetL2 Ω) :
    aFormJet Ω (f1 + f2) g = aFormJet Ω f1 g + aFormJet Ω f2 g := by
  unfold aFormJet
  simp only [PiLp.add_apply]
  have h : (f1.ofLp .uxx + f2.ofLp .uxx) + (f1.ofLp .uyy + f2.ofLp .uyy) =
      (f1.ofLp .uxx + f1.ofLp .uyy) + (f2.ofLp .uxx + f2.ofLp .uyy) := by abel
  rw [h, inner_add_left]

theorem aFormJet_add_right (Ω : Set (ℝ × ℝ)) (f g1 g2 : JetL2 Ω) :
    aFormJet Ω f (g1 + g2) = aFormJet Ω f g1 + aFormJet Ω f g2 := by
  rw [aFormJet_symm, aFormJet_add_left, aFormJet_symm Ω g1 f, aFormJet_symm Ω g2 f]

theorem bFormJet_add_left (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f1 f2 g : JetL2 Ω) :
    bFormJet Ω kind (f1 + f2) g = bFormJet Ω kind f1 g + bFormJet Ω kind f2 g := by
  cases kind with
  | buckling =>
    unfold bFormJet
    simp only [PiLp.add_apply, inner_add_left]
    ring
  | plate =>
    unfold bFormJet
    simp only [PiLp.add_apply, inner_add_left]

theorem bFormJet_add_right (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f g1 g2 : JetL2 Ω) :
    bFormJet Ω kind f (g1 + g2) = bFormJet Ω kind f g1 + bFormJet Ω kind f g2 := by
  rw [bFormJet_symm, bFormJet_add_left, bFormJet_symm Ω kind g1 f, bFormJet_symm Ω kind g2 f]

theorem aFormJet_smul_left (Ω : Set (ℝ × ℝ)) (c : ℝ) (f g : JetL2 Ω) :
    aFormJet Ω (c • f) g = c * aFormJet Ω f g := by
  unfold aFormJet
  simp only [PiLp.smul_apply, ← smul_add, real_inner_smul_left]

theorem aFormJet_smul_right (Ω : Set (ℝ × ℝ)) (c : ℝ) (f g : JetL2 Ω) :
    aFormJet Ω f (c • g) = c * aFormJet Ω f g := by
  rw [aFormJet_symm, aFormJet_smul_left, aFormJet_symm]

theorem bFormJet_smul_left (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (c : ℝ) (f g : JetL2 Ω) :
    bFormJet Ω kind (c • f) g = c * bFormJet Ω kind f g := by
  cases kind with
  | buckling =>
    unfold bFormJet
    simp only [PiLp.smul_apply, real_inner_smul_left]
    ring
  | plate =>
    unfold bFormJet
    simp only [PiLp.smul_apply, real_inner_smul_left]

theorem bFormJet_smul_right (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (c : ℝ) (f g : JetL2 Ω) :
    bFormJet Ω kind f (c • g) = c * bFormJet Ω kind f g := by
  rw [bFormJet_symm, bFormJet_smul_left, bFormJet_symm]

theorem aFormJet_sub_self (Ω : Set (ℝ × ℝ)) (f g : JetL2 Ω) :
    aFormJet Ω (f - g) (f - g) = aFormJet Ω f f - 2 * aFormJet Ω f g + aFormJet Ω g g := by
  have hsub : f - g = f + (-1 : ℝ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub, aFormJet_add_left, aFormJet_add_right, aFormJet_add_right,
    aFormJet_smul_left, aFormJet_smul_left, aFormJet_smul_right, aFormJet_smul_right,
    aFormJet_symm Ω g f]
  ring

theorem bFormJet_sub_self (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f g : JetL2 Ω) :
    bFormJet Ω kind (f - g) (f - g) =
      bFormJet Ω kind f f - 2 * bFormJet Ω kind f g + bFormJet Ω kind g g := by
  have hsub : f - g = f + (-1 : ℝ) • g := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub, bFormJet_add_left, bFormJet_add_right, bFormJet_add_right,
    bFormJet_smul_left, bFormJet_smul_left, bFormJet_smul_right, bFormJet_smul_right,
    bFormJet_symm Ω kind g f]
  ring

theorem aFormJet_add_self (Ω : Set (ℝ × ℝ)) (f g : JetL2 Ω) :
    aFormJet Ω (f + g) (f + g) = aFormJet Ω f f + 2 * aFormJet Ω f g + aFormJet Ω g g := by
  rw [aFormJet_add_left, aFormJet_add_right, aFormJet_add_right, aFormJet_symm Ω g f]
  ring

theorem bFormJet_add_self (Ω : Set (ℝ × ℝ)) (kind : ProblemKind) (f g : JetL2 Ω) :
    bFormJet Ω kind (f + g) (f + g) =
      bFormJet Ω kind f f + 2 * bFormJet Ω kind f g + bFormJet Ω kind g g := by
  rw [bFormJet_add_left, bFormJet_add_right, bFormJet_add_right, bFormJet_symm Ω kind g f]
  ring

theorem inner_toLp_eq_setIntegral {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ z in Ω, f z * g z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hfz hgz
  simp [hfz, hgz, mul_comm]

theorem inner_smoothJet_apply (Ω : Set (ℝ × ℝ)) (φ ψ : SmoothCompactSupport Ω) (β δ : DerivOrder) :
    ⟪(smoothJetLp Ω φ).ofLp β, (smoothJetLp Ω ψ).ofLp δ⟫ =
      ∫ z in Ω, rawDeriv β φ.toFun z * rawDeriv δ ψ.toFun z :=
  inner_toLp_eq_setIntegral (φ.memLp_rawDeriv β) (ψ.memLp_rawDeriv δ)

theorem norm_sq_smoothJet_apply (Ω : Set (ℝ × ℝ)) (φ : SmoothCompactSupport Ω) (β : DerivOrder) :
    ‖(smoothJetLp Ω φ).ofLp β‖ ^ 2 = ∫ z in Ω, (rawDeriv β φ.toFun z) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_smoothJet_apply]
  congr 1
  funext z
  ring

/-- Weak derivative integration by parts on $H^2_0(\Omega)$ against $\psi \in C^\infty_c(\Omega)$:
`⟪u_ux, ψ_u⟫ = -⟪u_u, (derivX ψ)_u⟫` and `⟪u_uy, ψ_u⟫ = -⟪u_u, (derivY ψ)_u⟫`. -/
theorem inner_h2Zero_ux_smooth (Ω : Set (ℝ × ℝ)) (u : H2Zero Ω) (ψ : SmoothCompactSupport Ω) :
    ⟪u.1.ofLp .ux, (smoothJetLp Ω ψ).ofLp .u⟫ =
      -⟪u.1.ofLp .u, (smoothJetLp Ω ψ.derivX).ofLp .u⟫ := by
  revert u
  apply h2Zero_eq_of_smooth
    (F := fun f => ⟪f.ofLp .ux, (smoothJetLp Ω ψ).ofLp .u⟫)
    (G := fun f => -⟪f.ofLp .u, (smoothJetLp Ω ψ.derivX).ofLp .u⟫)
  · exact continuous_inner.comp ((continuous_ofLp_apply Ω .ux).prodMk continuous_const)
  · exact (continuous_inner.comp ((continuous_ofLp_apply Ω .u).prodMk continuous_const)).neg
  · intro φ
    rw [inner_smoothJet_apply, inner_smoothJet_apply]
    let Ψ : ℝ × ℝ → ℝ := fun z => φ.toFun z * ψ.toFun z
    have h0 : (∫ z in Ω, dx Ψ z) = 0 :=
      setIntegral_dx_eq_zero (φ.smooth.mul ψ.smooth) (φ.compactSupport.mul_right)
        ((tsupport_mul_left_subset φ.toFun ψ.toFun).trans φ.tsupport_subset)
    have hdx : dx Ψ = fun z =>
        rawDeriv .ux φ.toFun z * rawDeriv .u ψ.toFun z +
          rawDeriv .u φ.toFun z * rawDeriv .u ψ.derivX.toFun z := by
      funext z
      exact dx_mul (differentiable_of_smooth φ.smooth) (differentiable_of_smooth ψ.smooth) z
    have hi1 : Integrable (fun z => rawDeriv .ux φ.toFun z * rawDeriv .u ψ.toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .ux).integrable_mul (ψ.memLp_rawDeriv .u)
    have hi2 : Integrable (fun z => rawDeriv .u φ.toFun z * rawDeriv .u ψ.derivX.toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .u).integrable_mul (ψ.derivX.memLp_rawDeriv .u)
    rw [hdx, integral_add hi1 hi2] at h0
    linarith

theorem inner_h2Zero_uy_smooth (Ω : Set (ℝ × ℝ)) (u : H2Zero Ω) (ψ : SmoothCompactSupport Ω) :
    ⟪u.1.ofLp .uy, (smoothJetLp Ω ψ).ofLp .u⟫ =
      -⟪u.1.ofLp .u, (smoothJetLp Ω ψ.derivY).ofLp .u⟫ := by
  revert u
  apply h2Zero_eq_of_smooth
    (F := fun f => ⟪f.ofLp .uy, (smoothJetLp Ω ψ).ofLp .u⟫)
    (G := fun f => -⟪f.ofLp .u, (smoothJetLp Ω ψ.derivY).ofLp .u⟫)
  · exact continuous_inner.comp ((continuous_ofLp_apply Ω .uy).prodMk continuous_const)
  · exact (continuous_inner.comp ((continuous_ofLp_apply Ω .u).prodMk continuous_const)).neg
  · intro φ
    rw [inner_smoothJet_apply, inner_smoothJet_apply]
    let Ψ : ℝ × ℝ → ℝ := fun z => φ.toFun z * ψ.toFun z
    have h0 : (∫ z in Ω, dy Ψ z) = 0 :=
      setIntegral_dy_eq_zero (φ.smooth.mul ψ.smooth) (φ.compactSupport.mul_right)
        ((tsupport_mul_left_subset φ.toFun ψ.toFun).trans φ.tsupport_subset)
    have hdy : dy Ψ = fun z =>
        rawDeriv .uy φ.toFun z * rawDeriv .u ψ.toFun z +
          rawDeriv .u φ.toFun z * rawDeriv .u ψ.derivY.toFun z := by
      funext z
      exact dy_mul (differentiable_of_smooth φ.smooth) (differentiable_of_smooth ψ.smooth) z
    have hi1 : Integrable (fun z => rawDeriv .uy φ.toFun z * rawDeriv .u ψ.toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .uy).integrable_mul (ψ.memLp_rawDeriv .u)
    have hi2 : Integrable (fun z => rawDeriv .u φ.toFun z * rawDeriv .u ψ.derivY.toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .u).integrable_mul (ψ.derivY.memLp_rawDeriv .u)
    rw [hdy, integral_add hi1 hi2] at h0
    linarith

theorem inner_h2Zero_rawDeriv_zero_of_u_zero (Ω : Set (ℝ × ℝ)) (u : H2Zero Ω)
    (hu0 : u.1.ofLp .u = 0) (ψ : SmoothCompactSupport Ω) (β : DerivOrder) :
    ⟪u.1.ofLp β, (smoothJetLp Ω ψ).ofLp .u⟫ = 0 := by
  cases β with
  | u => rw [hu0, inner_zero_left]
  | ux => rw [inner_h2Zero_ux_smooth, hu0, inner_zero_left, neg_zero]
  | uy => rw [inner_h2Zero_uy_smooth, hu0, inner_zero_left, neg_zero]
  | uxx =>
    revert u
    suffices ∀ u : H2Zero Ω,
        ⟪u.1.ofLp .uxx, (smoothJetLp Ω ψ).ofLp .u⟫ =
          ⟪u.1.ofLp .u, (smoothJetLp Ω ψ.derivX.derivX).ofLp .u⟫ by
      intro u hu0; rw [this u, hu0, inner_zero_left]
    apply h2Zero_eq_of_smooth
      (F := fun f => ⟪f.ofLp .uxx, (smoothJetLp Ω ψ).ofLp .u⟫)
      (G := fun f => ⟪f.ofLp .u, (smoothJetLp Ω ψ.derivX.derivX).ofLp .u⟫)
    · exact continuous_inner.comp ((continuous_ofLp_apply Ω .uxx).prodMk continuous_const)
    · exact continuous_inner.comp ((continuous_ofLp_apply Ω .u).prodMk continuous_const)
    · intro φ
      have h1 := inner_h2Zero_ux_smooth Ω ⟨smoothJetLp Ω φ.derivX, smoothJetLp_mem_h2Zero Ω φ.derivX⟩ ψ
      have h2 := inner_h2Zero_ux_smooth Ω ⟨smoothJetLp Ω φ, smoothJetLp_mem_h2Zero Ω φ⟩ ψ.derivX
      have heq1 : (smoothJetLp Ω φ.derivX).ofLp .ux = (smoothJetLp Ω φ).ofLp .uxx := rfl
      have heq2 : (smoothJetLp Ω φ.derivX).ofLp .u = (smoothJetLp Ω φ).ofLp .ux := rfl
      rw [heq1, heq2, h2, neg_neg] at h1
      exact h1
  | uxy =>
    revert u
    suffices ∀ u : H2Zero Ω,
        ⟪u.1.ofLp .uxy, (smoothJetLp Ω ψ).ofLp .u⟫ =
          ⟪u.1.ofLp .u, (smoothJetLp Ω ψ.derivY.derivX).ofLp .u⟫ by
      intro u hu0; rw [this u, hu0, inner_zero_left]
    apply h2Zero_eq_of_smooth
      (F := fun f => ⟪f.ofLp .uxy, (smoothJetLp Ω ψ).ofLp .u⟫)
      (G := fun f => ⟪f.ofLp .u, (smoothJetLp Ω ψ.derivY.derivX).ofLp .u⟫)
    · exact continuous_inner.comp ((continuous_ofLp_apply Ω .uxy).prodMk continuous_const)
    · exact continuous_inner.comp ((continuous_ofLp_apply Ω .u).prodMk continuous_const)
    · intro φ
      have h1 := inner_h2Zero_uy_smooth Ω ⟨smoothJetLp Ω φ.derivX, smoothJetLp_mem_h2Zero Ω φ.derivX⟩ ψ
      have h2 := inner_h2Zero_ux_smooth Ω ⟨smoothJetLp Ω φ, smoothJetLp_mem_h2Zero Ω φ⟩ ψ.derivY
      have heq1 : (smoothJetLp Ω φ.derivX).ofLp .uy = (smoothJetLp Ω φ).ofLp .uxy := rfl
      have heq2 : (smoothJetLp Ω φ.derivX).ofLp .u = (smoothJetLp Ω φ).ofLp .ux := rfl
      rw [heq1, heq2, h2, neg_neg] at h1
      exact h1
  | uyy =>
    revert u
    suffices ∀ u : H2Zero Ω,
        ⟪u.1.ofLp .uyy, (smoothJetLp Ω ψ).ofLp .u⟫ =
          ⟪u.1.ofLp .u, (smoothJetLp Ω ψ.derivY.derivY).ofLp .u⟫ by
      intro u hu0; rw [this u, hu0, inner_zero_left]
    apply h2Zero_eq_of_smooth
      (F := fun f => ⟪f.ofLp .uyy, (smoothJetLp Ω ψ).ofLp .u⟫)
      (G := fun f => ⟪f.ofLp .u, (smoothJetLp Ω ψ.derivY.derivY).ofLp .u⟫)
    · exact continuous_inner.comp ((continuous_ofLp_apply Ω .uyy).prodMk continuous_const)
    · exact continuous_inner.comp ((continuous_ofLp_apply Ω .u).prodMk continuous_const)
    · intro φ
      have h1 := inner_h2Zero_uy_smooth Ω ⟨smoothJetLp Ω φ.derivY, smoothJetLp_mem_h2Zero Ω φ.derivY⟩ ψ
      have h2 := inner_h2Zero_uy_smooth Ω ⟨smoothJetLp Ω φ, smoothJetLp_mem_h2Zero Ω φ⟩ ψ.derivY
      have heq1 : (smoothJetLp Ω φ.derivY).ofLp .uy = (smoothJetLp Ω φ).ofLp .uyy := rfl
      have heq2 : (smoothJetLp Ω φ.derivY).ofLp .u = (smoothJetLp Ω φ).ofLp .uy := rfl
      rw [heq1, heq2, h2, neg_neg] at h1
      exact h1

/-- Any $u \in H^2_0(\Omega)$ whose $L^2(\Omega)$ base component vanishes is identically zero as a
2-jet (`u = 0`). -/
theorem h2Zero_eq_zero_of_u_eq_zero (Ω : Set (ℝ × ℝ)) {u : H2Zero Ω}
    (hu0 : u.1.ofLp .u = 0) : u = 0 := by
  have horth : ∀ ψ : SmoothCompactSupport Ω, ⟪u.1, smoothJetLp Ω ψ⟫ = 0 := by
    intro ψ
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro β _
    have hcomp : (smoothJetLp Ω ψ).ofLp β =
        (smoothJetLp Ω (match β with
          | .u => ψ
          | .ux => ψ.derivX
          | .uy => ψ.derivY
          | .uxx => ψ.derivX.derivX
          | .uxy => ψ.derivX.derivY
          | .uyy => ψ.derivY.derivY)).ofLp .u := by
      cases β <;> rfl
    rw [hcomp]
    exact inner_h2Zero_rawDeriv_zero_of_u_zero Ω u hu0 _ β
  have hself : ⟪u.1, u.1⟫ = 0 :=
    h2Zero_eq_of_smooth (continuous_const.inner continuous_id) continuous_const horth u
  exact Subtype.ext (inner_self_eq_zero.mp hself)

/-- Poincaré inequality $\|f_u\|_{L^2(\Omega)}^2 \le 4 R^2 (\|f_{ux}\|^2 + \|f_{uy}\|^2)$ on
$H^2_0(\Omega)$ when $\Omega \subseteq B(0, R)$ (first part of Lemma 2.1). -/
theorem norm_u_sq_le_grad_sq {Ω : Set (ℝ × ℝ)} {R : ℝ} (hR : 0 < R)
    (hΩ : Ω ⊆ Metric.ball (0 : ℝ × ℝ) R) :
    ∀ u : H2Zero Ω, ‖u.1.ofLp .u‖ ^ 2 ≤ 4 * R ^ 2 * bFormJet Ω .buckling u.1 u.1 := by
  apply h2Zero_le_of_smooth (F := fun f => ‖f.ofLp .u‖ ^ 2)
    (G := fun f => 4 * R ^ 2 * bFormJet Ω .buckling f f)
  · exact ((continuous_ofLp_apply Ω .u).norm).pow 2
  · exact continuous_const.mul (continuous_bFormJet_diag Ω .buckling)
  · intro φ
    rw [norm_sq_smoothJet_apply]
    unfold bFormJet
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_sq_smoothJet_apply, norm_sq_smoothJet_apply]
    have htsup_ball : tsupport φ.toFun ⊆ Metric.ball (0 : ℝ × ℝ) R :=
      φ.tsupport_subset.trans hΩ
    have hvanφ : ∀ x y : ℝ, R ≤ |x| → φ.toFun (x, y) = 0 := by
      intro x y hx
      apply apply_eq_zero_of_nmem_tsupport
      intro hmem
      have hb := norm_prod_bounds (htsup_ball hmem)
      linarith [hb.1]
    have hvandx : ∀ x y : ℝ, R ≤ |x| → dx φ.toFun (x, y) = 0 := by
      intro x y hx
      apply apply_eq_zero_of_nmem_tsupport
      intro hmem
      have hb := norm_prod_bounds (htsup_ball (tsupport_dx_subset φ.toFun hmem))
      linarith [hb.1]
    have hsub_u2 : tsupport (fun z => (φ.toFun z) ^ 2) ⊆ tsupport φ.toFun := by
      refine closure_minimal ?_ (isClosed_tsupport _)
      intro z hz
      apply subset_tsupport
      intro h0; apply hz; simp [h0]
    have hsub_u2' : tsupport (fun z => (φ.toFun z) ^ 2) ⊆ Ω :=
      hsub_u2.trans φ.tsupport_subset
    have hsub_dx2_0 : tsupport (fun z => (dx φ.toFun z) ^ 2) ⊆ tsupport (dx φ.toFun) := by
      refine closure_minimal ?_ (isClosed_tsupport _)
      intro z hz
      apply subset_tsupport
      intro h0; apply hz; simp [h0]
    have hsub_dx2 : tsupport (fun z => (dx φ.toFun z) ^ 2) ⊆ Ω :=
      hsub_dx2_0.trans ((tsupport_dx_subset φ.toFun).trans φ.tsupport_subset)
    change (∫ z in Ω, (φ.toFun z) ^ 2) ≤
      4 * R ^ 2 * ((∫ z in Ω, (dx φ.toFun z) ^ 2) + ∫ z in Ω, (dy φ.toFun z) ^ 2)
    rw [setIntegral_eq_global_of_tsupport_subset hsub_u2',
      setIntegral_eq_global_of_tsupport_subset hsub_dx2]
    have hdy_nonneg : 0 ≤ ∫ z in Ω, (dy φ.toFun z) ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    suffices hmain : (∫ z : ℝ × ℝ, (φ.toFun z) ^ 2) ≤
        4 * R ^ 2 * ∫ z : ℝ × ℝ, (dx φ.toFun z) ^ 2 by
      nlinarith
    have hint_u : Integrable (fun z : ℝ × ℝ => (φ.toFun z) ^ 2) volume :=
      (φ.smooth.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact φ.compactSupport
          ((subset_tsupport _).trans hsub_u2))
    have hint_dx : Integrable (fun z : ℝ × ℝ => (dx φ.toFun z) ^ 2) volume :=
      ((contDiff_dx φ.smooth).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_dx φ.compactSupport)
          ((subset_tsupport _).trans hsub_dx2_0))
    rw [Measure.volume_eq_prod ℝ ℝ] at hint_u hint_dx ⊢
    rw [integral_prod_symm _ hint_u, integral_prod_symm _ hint_dx, ← integral_const_mul]
    apply integral_mono
    · exact hint_u.swap.integral_prod_left
    · exact (hint_dx.swap.integral_prod_left).const_mul (4 * R ^ 2)
    · intro y
      dsimp only
      rw [integral_real_eq_intervalIntegral_of_vanish (le_of_lt hR)
        (fun x hx => by rw [hvanφ x y hx]; ring),
        integral_real_eq_intervalIntegral_of_vanish (le_of_lt hR)
        (fun x hx => by rw [hvandx x y hx]; ring)]
      have hcont_dx : Continuous (fun t : ℝ => dx φ.toFun (t, y)) :=
        (contDiff_dx φ.smooth).continuous.comp (continuous_id.prodMk continuous_const)
      have hcont_u2 : Continuous (fun x : ℝ => (φ.toFun (x, y)) ^ 2) :=
        (φ.smooth.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
      set J := ∫ t in (-R)..R, (dx φ.toFun (t, y)) ^ 2
      have hJ_nonneg : 0 ≤ J :=
        intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
      have hpt : ∀ x ∈ Set.Icc (-R) R, (φ.toFun (x, y)) ^ 2 ≤ 2 * R * J := by
        intro x ⟨hx1, hx2⟩
        have hderiv : ∀ t ∈ Set.uIcc (-R) x,
            HasDerivAt (fun s => φ.toFun (s, y)) (dx φ.toFun (t, y)) t :=
          fun t _ => hasDerivAt_slice_x (differentiable_of_smooth φ.smooth) t y
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont_dx.intervalIntegrable (-R) x)
        have hleft0 : φ.toFun (-R, y) = 0 := hvanφ (-R) y (by rw [abs_neg, abs_of_pos hR])
        rw [hleft0, sub_zero] at hftc
        rw [← hftc]
        have hcs := sq_intervalIntegral_le hx1 hcont_dx
        have hmono : (∫ t in (-R)..x, (dx φ.toFun (t, y)) ^ 2) ≤ J := by
          apply intervalIntegral.integral_mono_interval (le_refl (-R)) hx1 hx2
          · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
          · exact (hcont_dx.pow 2).intervalIntegrable (-R) R
        have hsub_nonneg : 0 ≤ ∫ t in (-R)..x, (dx φ.toFun (t, y)) ^ 2 :=
          intervalIntegral.integral_nonneg hx1 (fun _ _ => sq_nonneg _)
        nlinarith
      have hconst_int : (∫ _ in (-R)..R, (2 * R * J)) = 4 * R ^ 2 * J := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst_int]
      exact intervalIntegral.integral_mono_on (by linarith)
        (hcont_u2.intervalIntegrable (-R) R) intervalIntegrable_const hpt

/-- Green identity $\|\nabla f\|_{L^2(\Omega)}^2 = -\langle f_u, f_{uxx} + f_{uyy}\rangle_{L^2(\Omega)}$
on $H^2_0(\Omega)$ (second part of Lemma 2.1). -/
theorem grad_eq_neg_inner_u_lap (Ω : Set (ℝ × ℝ)) :
    ∀ u : H2Zero Ω,
      bFormJet Ω .buckling u.1 u.1 = -⟪u.1.ofLp .u, u.1.ofLp .uxx + u.1.ofLp .uyy⟫ := by
  apply h2Zero_eq_of_smooth (F := fun f => bFormJet Ω .buckling f f)
    (G := fun f => -⟪f.ofLp .u, f.ofLp .uxx + f.ofLp .uyy⟫)
  · exact continuous_bFormJet_diag Ω .buckling
  · exact (continuous_inner.comp ((continuous_ofLp_apply Ω .u).prodMk
      ((continuous_ofLp_apply Ω .uxx).add (continuous_ofLp_apply Ω .uyy)))).neg
  · intro φ
    dsimp only [bFormJet]
    rw [inner_add_right, inner_smoothJet_apply, inner_smoothJet_apply,
      inner_smoothJet_apply, inner_smoothJet_apply]
    let Ψx : ℝ × ℝ → ℝ := fun z => φ.toFun z * dx φ.toFun z
    let Ψy : ℝ × ℝ → ℝ := fun z => φ.toFun z * dy φ.toFun z
    have h0x : (∫ z in Ω, dx Ψx z) = 0 :=
      setIntegral_dx_eq_zero (φ.smooth.mul (contDiff_dx φ.smooth))
        (φ.compactSupport.mul_right)
        ((tsupport_mul_left_subset φ.toFun (dx φ.toFun)).trans φ.tsupport_subset)
    have h0y : (∫ z in Ω, dy Ψy z) = 0 :=
      setIntegral_dy_eq_zero (φ.smooth.mul (contDiff_dy φ.smooth))
        (φ.compactSupport.mul_right)
        ((tsupport_mul_left_subset φ.toFun (dy φ.toFun)).trans φ.tsupport_subset)
    have hdf := differentiable_of_smooth φ.smooth
    have hdfx := differentiable_of_smooth (contDiff_dx φ.smooth)
    have hdfy := differentiable_of_smooth (contDiff_dy φ.smooth)
    have hdxΨ : dx Ψx = fun z =>
        rawDeriv .ux φ.toFun z * rawDeriv .ux φ.toFun z +
          rawDeriv .u φ.toFun z * rawDeriv .uxx φ.toFun z := by
      funext z; exact dx_mul hdf hdfx z
    have hdyΨ : dy Ψy = fun z =>
        rawDeriv .uy φ.toFun z * rawDeriv .uy φ.toFun z +
          rawDeriv .u φ.toFun z * rawDeriv .uyy φ.toFun z := by
      funext z; exact dy_mul hdf hdfy z
    have hi_ux : Integrable (fun z => rawDeriv .ux φ.toFun z * rawDeriv .ux φ.toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .ux).integrable_mul (φ.memLp_rawDeriv .ux)
    have hi_uy : Integrable (fun z => rawDeriv .uy φ.toFun z * rawDeriv .uy φ.toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .uy).integrable_mul (φ.memLp_rawDeriv .uy)
    have hi_uxx : Integrable (fun z => rawDeriv .u φ.toFun z * rawDeriv .uxx φ.toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .u).integrable_mul (φ.memLp_rawDeriv .uxx)
    have hi_uyy : Integrable (fun z => rawDeriv .u φ.toFun z * rawDeriv .uyy φ.toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .u).integrable_mul (φ.memLp_rawDeriv .uyy)
    rw [hdxΨ, integral_add hi_ux hi_uxx] at h0x
    rw [hdyΨ, integral_add hi_uy hi_uyy] at h0y
    linarith

/-- Gradient-Laplacian Poincaré bound $\|\nabla f\|_{L^2(\Omega)}^2 \le 4 R^2 a_\Omega(f, f)$ on
$H^2_0(\Omega)$ when $\Omega \subseteq B(0, R)$ (third part of Lemma 2.1). -/
theorem grad_sq_le_aForm {Ω : Set (ℝ × ℝ)} {R : ℝ} (hR : 0 < R)
    (hΩ : Ω ⊆ Metric.ball (0 : ℝ × ℝ) R) (u : H2Zero Ω) :
    bFormJet Ω .buckling u.1 u.1 ≤ 4 * R ^ 2 * aFormJet Ω u.1 u.1 := by
  have hpoinc := norm_u_sq_le_grad_sq hR hΩ u
  have hgreen := grad_eq_neg_inner_u_lap Ω u
  have hb_nonneg : 0 ≤ bFormJet Ω .buckling u.1 u.1 := bFormJet_self_nonneg Ω .buckling u.1
  have hcs : |⟪u.1.ofLp .u, u.1.ofLp .uxx + u.1.ofLp .uyy⟫| ≤
      ‖u.1.ofLp .u‖ * ‖u.1.ofLp .uxx + u.1.ofLp .uyy‖ :=
    abs_real_inner_le_norm _ _
  have hb_le : bFormJet Ω .buckling u.1 u.1 ≤
      ‖u.1.ofLp .u‖ * ‖u.1.ofLp .uxx + u.1.ofLp .uyy‖ := by
    calc bFormJet Ω .buckling u.1 u.1
        = |bFormJet Ω .buckling u.1 u.1| := (abs_of_nonneg hb_nonneg).symm
      _ = |⟪u.1.ofLp .u, u.1.ofLp .uxx + u.1.ofLp .uyy⟫| := by rw [hgreen, abs_neg]
      _ ≤ ‖u.1.ofLp .u‖ * ‖u.1.ofLp .uxx + u.1.ofLp .uyy‖ := hcs
  have hprod_nonneg : 0 ≤ ‖u.1.ofLp .u‖ * ‖u.1.ofLp .uxx + u.1.ofLp .uyy‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hneg_le : -(‖u.1.ofLp .u‖ * ‖u.1.ofLp .uxx + u.1.ofLp .uyy‖) ≤
      bFormJet Ω .buckling u.1 u.1 := by linarith
  have hsq : (bFormJet Ω .buckling u.1 u.1) ^ 2 ≤
      ‖u.1.ofLp .u‖ ^ 2 * ‖u.1.ofLp .uxx + u.1.ofLp .uyy‖ ^ 2 := by
    calc (bFormJet Ω .buckling u.1 u.1) ^ 2
        ≤ (‖u.1.ofLp .u‖ * ‖u.1.ofLp .uxx + u.1.ofLp .uyy‖) ^ 2 := sq_le_sq' hneg_le hb_le
      _ = ‖u.1.ofLp .u‖ ^ 2 * ‖u.1.ofLp .uxx + u.1.ofLp .uyy‖ ^ 2 := by ring
  have ha_eq : ‖u.1.ofLp .uxx + u.1.ofLp .uyy‖ ^ 2 = aFormJet Ω u.1 u.1 :=
    (real_inner_self_eq_norm_sq _).symm
  rw [ha_eq] at hsq
  have ha_nonneg : 0 ≤ aFormJet Ω u.1 u.1 := aFormJet_self_nonneg Ω u.1
  have hprod : ‖u.1.ofLp .u‖ ^ 2 * aFormJet Ω u.1 u.1 ≤
      (4 * R ^ 2 * bFormJet Ω .buckling u.1 u.1) * aFormJet Ω u.1 u.1 :=
    mul_le_mul_of_nonneg_right hpoinc ha_nonneg
  by_cases hb0 : bFormJet Ω .buckling u.1 u.1 = 0
  · rw [hb0]; positivity
  · have hb_pos : 0 < bFormJet Ω .buckling u.1 u.1 := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
    nlinarith

/-- Exact Hessian-Laplacian isometric identity $\|f_{xx}\|^2 + 2\|f_{xy}\|^2 + \|f_{yy}\|^2 =
a_\Omega(f, f)$ on $H^2_0(\Omega)$ (fourth part of Lemma 2.1). -/
theorem hessian_eq_aForm (Ω : Set (ℝ × ℝ)) :
    ∀ u : H2Zero Ω,
      ‖u.1.ofLp .uxx‖ ^ 2 + 2 * ‖u.1.ofLp .uxy‖ ^ 2 + ‖u.1.ofLp .uyy‖ ^ 2 =
        aFormJet Ω u.1 u.1 := by
  apply h2Zero_eq_of_smooth
    (F := fun f => ‖f.ofLp .uxx‖ ^ 2 + 2 * ‖f.ofLp .uxy‖ ^ 2 + ‖f.ofLp .uyy‖ ^ 2)
    (G := fun f => aFormJet Ω f f)
  · exact ((((continuous_ofLp_apply Ω .uxx).norm).pow 2).add
      (continuous_const.mul (((continuous_ofLp_apply Ω .uxy).norm).pow 2))).add
      (((continuous_ofLp_apply Ω .uyy).norm).pow 2)
  · exact continuous_aFormJet_diag Ω
  · intro φ
    unfold aFormJet
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hcomm : ⟪(smoothJetLp Ω φ).ofLp .uyy, (smoothJetLp Ω φ).ofLp .uxx⟫ =
        ⟪(smoothJetLp Ω φ).ofLp .uxx, (smoothJetLp Ω φ).ofLp .uyy⟫ :=
      real_inner_comm _ _
    suffices hmix : ⟪(smoothJetLp Ω φ).ofLp .uxx, (smoothJetLp Ω φ).ofLp .uyy⟫ =
        ‖(smoothJetLp Ω φ).ofLp .uxy‖ ^ 2 by
      rw [hcomm, hmix]; ring
    rw [inner_smoothJet_apply, norm_sq_smoothJet_apply]
    let Ψ1 : ℝ × ℝ → ℝ := fun z => dx φ.toFun z * dy (dy φ.toFun) z
    let Ψ2 : ℝ × ℝ → ℝ := fun z => dx φ.toFun z * dy (dx φ.toFun) z
    have hfx_smooth := contDiff_dx φ.smooth
    have hfy_smooth := contDiff_dy φ.smooth
    have hfyy_smooth := contDiff_dy hfy_smooth
    have hfxy_smooth := contDiff_dy hfx_smooth
    have hfx_comp := hasCompactSupport_dx φ.compactSupport
    have h01 : (∫ z in Ω, dx Ψ1 z) = 0 :=
      setIntegral_dx_eq_zero (hfx_smooth.mul hfyy_smooth)
        hfx_comp.mul_right
        ((tsupport_mul_left_subset _ _).trans ((tsupport_dx_subset _).trans φ.tsupport_subset))
    have h02 : (∫ z in Ω, dy Ψ2 z) = 0 :=
      setIntegral_dy_eq_zero (hfx_smooth.mul hfxy_smooth)
        hfx_comp.mul_right
        ((tsupport_mul_left_subset _ _).trans ((tsupport_dx_subset _).trans φ.tsupport_subset))
    have hschwarz3 : dx (dy (dy φ.toFun)) = dy (dy (dx φ.toFun)) := by
      rw [dx_dy_eq_dy_dx hfy_smooth, dx_dy_eq_dy_dx φ.smooth]
    have hdiff_eq : (fun z => dx Ψ1 z - dy Ψ2 z) = fun z =>
        rawDeriv .uxx φ.toFun z * rawDeriv .uyy φ.toFun z -
          (rawDeriv .uxy φ.toFun z) ^ 2 := by
      funext z
      dsimp only [Ψ1, Ψ2, rawDeriv]
      rw [dx_mul (differentiable_of_smooth hfx_smooth) (differentiable_of_smooth hfyy_smooth) z,
        dy_mul (differentiable_of_smooth hfx_smooth) (differentiable_of_smooth hfxy_smooth) z,
        hschwarz3]
      ring
    have hi1 : Integrable (dx Ψ1) (volume.restrict Ω) :=
      ((contDiff_dx (hfx_smooth.mul hfyy_smooth)).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_dx hfx_comp.mul_right)).restrict
    have hi2 : Integrable (dy Ψ2) (volume.restrict Ω) :=
      ((contDiff_dy (hfx_smooth.mul hfxy_smooth)).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_dy hfx_comp.mul_right)).restrict
    have hi_prod : Integrable (fun z => rawDeriv .uxx φ.toFun z * rawDeriv .uyy φ.toFun z)
        (volume.restrict Ω) :=
      (φ.memLp_rawDeriv .uxx).integrable_mul (φ.memLp_rawDeriv .uyy)
    have hi_sq : Integrable (fun z => (rawDeriv .uxy φ.toFun z) ^ 2) (volume.restrict Ω) := by
      have h := (φ.memLp_rawDeriv .uxy).integrable_mul (φ.memLp_rawDeriv .uxy)
      convert h using 1
      funext z; dsimp only [Pi.mul_apply]; ring
    have hsub0 : (∫ z in Ω, (dx Ψ1 z - dy Ψ2 z)) = 0 := by
      rw [integral_sub hi1 hi2, h01, h02, sub_self]
    rw [hdiff_eq, integral_sub hi_prod hi_sq] at hsub0
    linarith

/-- Full $H^2(\Omega)$-norm control by $a_\Omega(u, u)$ on bounded domains:
$\|u\|_{\mathrm{JetL2}\,\Omega}^2 \le (1 + 4 R^2 + 16 R^4) a_\Omega(u, u)$. -/
theorem jetL2_norm_sq_le_aForm {Ω : Set (ℝ × ℝ)} {R : ℝ} (hR : 0 < R)
    (hΩ : Ω ⊆ Metric.ball (0 : ℝ × ℝ) R) (u : H2Zero Ω) :
    ‖u.1‖ ^ 2 ≤ (1 + 4 * R ^ 2 + 16 * R ^ 4) * aFormJet Ω u.1 u.1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : (∑ i : DerivOrder, ‖u.1.ofLp i‖ ^ 2) =
      ‖u.1.ofLp .u‖ ^ 2 + (‖u.1.ofLp .ux‖ ^ 2 + ‖u.1.ofLp .uy‖ ^ 2) +
        (‖u.1.ofLp .uxx‖ ^ 2 + ‖u.1.ofLp .uxy‖ ^ 2 + ‖u.1.ofLp .uyy‖ ^ 2) := by
    have huniv : (Finset.univ : Finset DerivOrder) = {.u, .ux, .uy, .uxx, .uxy, .uyy} := rfl
    rw [huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    ring
  rw [hsum]
  have hu_le := norm_u_sq_le_grad_sq hR hΩ u
  have hgrad_le := grad_sq_le_aForm hR hΩ u
  have hhess := hessian_eq_aForm Ω u
  have hgrad_def : ‖u.1.ofLp .ux‖ ^ 2 + ‖u.1.ofLp .uy‖ ^ 2 = bFormJet Ω .buckling u.1 u.1 := by
    unfold bFormJet
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hxy_nonneg : 0 ≤ ‖u.1.ofLp .uxy‖ ^ 2 := sq_nonneg _
  have hu_a : ‖u.1.ofLp .u‖ ^ 2 ≤ 16 * R ^ 4 * aFormJet Ω u.1 u.1 := by
    calc ‖u.1.ofLp .u‖ ^ 2
        ≤ 4 * R ^ 2 * bFormJet Ω .buckling u.1 u.1 := hu_le
      _ ≤ 4 * R ^ 2 * (4 * R ^ 2 * aFormJet Ω u.1 u.1) :=
          mul_le_mul_of_nonneg_left hgrad_le (by positivity)
      _ = 16 * R ^ 4 * aFormJet Ω u.1 u.1 := by ring
  linarith

theorem aFormH2_pos_of_ne_zero {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {u : H2Zero Ω} (hu : u ≠ 0) :
    0 < aFormH2 Ω u u := by
  obtain ⟨R, hR, hball⟩ := hΩ.subset_ball_lt 0 (0 : ℝ × ℝ)
  have hnonneg : 0 ≤ aFormH2 Ω u u := aFormJet_self_nonneg Ω u.1
  refine lt_of_le_of_ne hnonneg (fun h0 => hu ?_)
  have hnorm_le := jetL2_norm_sq_le_aForm hR hball u
  change ‖u.1‖ ^ 2 ≤ (1 + 4 * R ^ 2 + 16 * R ^ 4) * aFormH2 Ω u u at hnorm_le
  rw [← h0, mul_zero] at hnorm_le
  have hnorm0 : ‖u.1‖ = 0 := by nlinarith [norm_nonneg u.1]
  exact Subtype.ext (norm_eq_zero.mp hnorm0)

theorem bFormH2_pos_of_ne_zero {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    (kind : ProblemKind) {u : H2Zero Ω} (hu : u ≠ 0) :
    0 < bFormH2 Ω kind u u := by
  obtain ⟨R, hR, hball⟩ := hΩ.subset_ball_lt 0 (0 : ℝ × ℝ)
  have hnonneg : 0 ≤ bFormH2 Ω kind u u := bFormJet_self_nonneg Ω kind u.1
  refine lt_of_le_of_ne hnonneg (fun h0 => hu ?_)
  cases kind with
  | buckling =>
    have hu_le := norm_u_sq_le_grad_sq hR hball u
    change ‖u.1.ofLp .u‖ ^ 2 ≤ 4 * R ^ 2 * bFormH2 Ω .buckling u u at hu_le
    rw [← h0, mul_zero] at hu_le
    have hu0 : u.1.ofLp .u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u.1.ofLp .u)])
    exact h2Zero_eq_zero_of_u_eq_zero Ω hu0
  | plate =>
    have hnorm0 : ‖u.1.ofLp .u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact h0.symm
    have hu0 : u.1.ofLp .u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u.1.ofLp .u)])
    exact h2Zero_eq_zero_of_u_eq_zero Ω hu0

/-! ### Bounded continuous multipliers `mulContLp` on $L^2(\Omega)$ for bounded $\Omega$ -/

theorem exists_nonneg_bound_on_bounded {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) :
    ∃ (R C : ℝ), 0 ≤ C ∧ Ω ⊆ Metric.closedBall (0 : ℝ × ℝ) R ∧
      ∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) R, ‖w z‖ ≤ C := by
  obtain ⟨R, hR, hball⟩ := hΩ.subset_ball_lt 0 (0 : ℝ × ℝ)
  have hsub : Ω ⊆ Metric.closedBall (0 : ℝ × ℝ) R := hball.trans Metric.ball_subset_closedBall
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ × ℝ) R) :=
    ProperSpace.isCompact_closedBall (0 : ℝ × ℝ) R
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨R, max 0 C0, le_max_left 0 C0, hsub, fun z hz => ?_⟩
  exact le_trans (hC0 z hz) (le_max_right 0 C0)

theorem ae_mem_closedBall_of_subset {Ω : Set (ℝ × ℝ)} {R : ℝ}
    (hsub : Ω ⊆ Metric.closedBall (0 : ℝ × ℝ) R) :
    ∀ᵐ z ∂(volume.restrict Ω), z ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
  have hm : MeasurableSet (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ :=
    Metric.isClosed_closedBall.measurableSet.compl
  rw [Filter.Eventually, mem_ae_iff]
  change (volume.restrict Ω) (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ = 0
  rw [Measure.restrict_apply hm]
  suffices (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ ∩ Ω = ∅ by simp [this]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hnot hz
  exact hnot (hsub hz)

theorem memLp_mul_of_bounded {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) (f : Lp ℝ 2 (volume.restrict Ω)) :
    MemLp (fun z => w z * (f : ℝ × ℝ → ℝ) z) 2 (volume.restrict Ω) := by
  obtain ⟨R, C, _, hsub, hC⟩ := exists_nonneg_bound_on_bounded hΩ hw
  have h_ae : ∀ᵐ z ∂(volume.restrict Ω),
      ‖w z * (f : ℝ × ℝ → ℝ) z‖ ≤ C * ‖(f : ℝ × ℝ → ℝ) z‖ := by
    filter_upwards [ae_mem_closedBall_of_subset hsub] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (fun z => w z * (f : ℝ × ℝ → ℝ) z) (volume.restrict Ω) :=
    show AEStronglyMeasurable (w * (f : ℝ × ℝ → ℝ)) (volume.restrict Ω) from
      hw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  exact MemLp.mono' ((Lp.memLp f).norm.const_mul C) hmeas h_ae

/-- Continuous linear multiplication operator $f \mapsto w \cdot f$ on $L^2(\Omega)$ for any
bounded $\Omega \subseteq \mathbb{R}^2$ and continuous $w : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def mulContLp (Ω : Set (ℝ × ℝ)) (hΩ : Bornology.IsBounded Ω)
    (w : ℝ × ℝ → ℝ) (hw : Continuous w) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_bounded hΩ hw f).toLp (fun z => w z * (f : ℝ × ℝ → ℝ) z)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add f g] with z hz
        simp only [hz, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c f] with z hz
        simp only [hz, Pi.smul_apply, smul_eq_mul]
        ring }
    (Classical.choose (Classical.choose_spec (exists_nonneg_bound_on_bounded hΩ hw)))
    (fun f => by
      let R := Classical.choose (exists_nonneg_bound_on_bounded hΩ hw)
      have hspec := Classical.choose_spec (exists_nonneg_bound_on_bounded hΩ hw)
      let C := Classical.choose hspec
      obtain ⟨hC0, hsub, hC⟩ := Classical.choose_spec hspec
      let tf : Lp ℝ 2 (volume.restrict Ω) :=
        (memLp_mul_of_bounded hΩ hw f).toLp (fun z => w z * (f : ℝ × ℝ → ℝ) z)
      change ‖tf‖ ≤ C * ‖f‖
      have h_ae : ∀ᵐ z ∂(volume.restrict Ω),
          ‖(tf : ℝ × ℝ → ℝ) z‖ ≤ ‖(C • (f : ℝ × ℝ → ℝ)) z‖ := by
        filter_upwards [(memLp_mul_of_bounded hΩ hw f).coeFn_toLp,
          ae_mem_closedBall_of_subset hsub] with z hcoe hz
        rw [hcoe, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
          show ‖C‖ = C from Real.norm_of_nonneg hC0]
        exact mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)
      have hel : eLpNorm (tf : ℝ × ℝ → ℝ) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm (f : ℝ × ℝ → ℝ) 2 (volume.restrict Ω) := by
        calc eLpNorm (tf : ℝ × ℝ → ℝ) 2 (volume.restrict Ω)
            ≤ eLpNorm (C • (f : ℝ × ℝ → ℝ)) 2 (volume.restrict Ω) :=
              eLpNorm_mono_ae (Lp.aestronglyMeasurable tf) h_ae
          _ = ENNReal.ofReal C * eLpNorm (f : ℝ × ℝ → ℝ) 2 (volume.restrict Ω) := by
              rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hC0]
      rw [Lp.norm_def, Lp.norm_def]
      have hfin : ENNReal.ofReal C * eLpNorm (f : ℝ × ℝ → ℝ) 2 (volume.restrict Ω) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
      have htr := (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top tf) hfin).mpr hel
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at htr
      exact htr)

theorem mulContLp_coeFn {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) (f : Lp ℝ 2 (volume.restrict Ω)) :
    (mulContLp Ω hΩ w hw f : ℝ × ℝ → ℝ) =ᵐ[volume.restrict Ω]
      fun z => w z * (f : ℝ × ℝ → ℝ) z :=
  (memLp_mul_of_bounded hΩ hw f).coeFn_toLp

theorem mulContLp_toLp {Ω : Set (ℝ × ℝ)} (hΩ : Bornology.IsBounded Ω)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hwf : MemLp (fun z => w z * f z) 2 (volume.restrict Ω)) :
    mulContLp Ω hΩ w hw (hf.toLp f) = hwf.toLp (fun z => w z * f z) := by
  rw [Lp.ext_iff]
  filter_upwards [mulContLp_coeFn hΩ hw (hf.toLp f), hf.coeFn_toLp, hwf.coeFn_toLp]
    with z h1 h2 h3
  rw [h1, h2, h3]

end TruthMines.BucklingPlateRatio
