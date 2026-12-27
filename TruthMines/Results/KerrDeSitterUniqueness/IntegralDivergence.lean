module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.Definitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Rectangle Divergence Theorems, Strict Positivity, and Neumann Harmonic Constancy

Establishes self-contained Fubini + 1D Fundamental Theorem of Calculus divergence
identities and strict positivity consequences on compact orbit rectangles
`Icc a₁ b₁ ×ˢ Icc a₂ b₂ ⊆ OrbitPlane` (`ℝ × ℝ`), bridging pointwise Fréchet
`weightedDivergence` and `conformalLaplacian` identities from `TruthMines.Core`
to global boundary-value uniqueness and Neumann harmonic constancy.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

theorem orbitRect_isCompact (a₁ b₁ a₂ b₂ : ℝ) : IsCompact (orbitRect a₁ b₁ a₂ b₂) :=
  isCompact_Icc.prod isCompact_Icc

theorem orbitRect_measurableSet (a₁ b₁ a₂ b₂ : ℝ) : MeasurableSet (orbitRect a₁ b₁ a₂ b₂) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem hasDerivAt_slice_first {G : OrbitPlane → ℝ} {x y : ℝ}
    (hG : DifferentiableAt ℝ G (x, y)) :
    HasDerivAt (fun t : ℝ => G (t, y)) (dxConformal G (x, y)) x := by
  have hp : HasDerivAt (fun t : ℝ => (t, y)) (1, (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hc := hG.hasFDerivAt.comp_hasDerivAt x hp
  exact hc

theorem hasDerivAt_slice_second {G : OrbitPlane → ℝ} {x y : ℝ}
    (hG : DifferentiableAt ℝ G (x, y)) :
    HasDerivAt (fun t : ℝ => G (x, t)) (dyConformal G (x, y)) y := by
  have hp : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hc := hG.hasFDerivAt.comp_hasDerivAt y hp
  exact hc

theorem contDiffOn_dxConformal {k : ℕ} {U : Set OrbitPlane} (hO : IsOpen U)
    {G : OrbitPlane → ℝ} (hG : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G U) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (dxConformal G) U := by
  intro p hp
  have hc : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G p := hG.contDiffAt (hO.mem_nhds hp)
  have hf : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ G) p :=
    hc.fderiv_right (m := k) (by norm_cast)
  exact ((ContinuousLinearMap.apply ℝ ℝ (directions 0)).contDiff.contDiffAt.comp p hf).contDiffWithinAt

theorem contDiffOn_dyConformal {k : ℕ} {U : Set OrbitPlane} (hO : IsOpen U)
    {G : OrbitPlane → ℝ} (hG : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G U) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (dyConformal G) U := by
  intro p hp
  have hc : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) G p := hG.contDiffAt (hO.mem_nhds hp)
  have hf : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ G) p :=
    hc.fderiv_right (m := k) (by norm_cast)
  exact ((ContinuousLinearMap.apply ℝ ℝ (directions 1)).contDiff.contDiffAt.comp p hf).contDiffWithinAt

/-- Integral of `∂_x G` over `[a₁, b₁] × [a₂, b₂]` equals `∫_{a₂}^{b₂} (G(b₁, y) - G(a₁, y)) dy`. -/
theorem rect_integral_dxConformal_eq_boundary
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {G : OrbitPlane → ℝ} (hG : ContDiffOn ℝ 1 G U) :
    (∫ p in orbitRect a₁ b₁ a₂ b₂, dxConformal G p) =
      ∫ y in a₂..b₂, (G (b₁, y) - G (a₁, y)) := by
  have hdx_cont : ContinuousOn (dxConformal G) (orbitRect a₁ b₁ a₂ b₂) :=
    (contDiffOn_dxConformal (k := 0) hO hG).continuousOn.mono hSub
  have hint_set : IntegrableOn (dxConformal G) (orbitRect a₁ b₁ a₂ b₂) volume :=
    hdx_cont.integrableOn_compact (orbitRect_isCompact a₁ b₁ a₂ b₂)
  let indG : OrbitPlane → ℝ := (orbitRect a₁ b₁ a₂ b₂).indicator (dxConformal G)
  have hint_ind : Integrable indG volume :=
    (integrable_indicator_iff (orbitRect_measurableSet a₁ b₁ a₂ b₂)).mpr hint_set
  rw [← integral_indicator (orbitRect_measurableSet a₁ b₁ a₂ b₂)]
  change (∫ p : OrbitPlane, indG p) = _
  rw [Measure.volume_eq_prod ℝ ℝ] at hint_ind ⊢
  rw [integral_prod_symm indG hint_ind]
  have houter : (∫ y : ℝ, ∫ x : ℝ, indG (x, y)) =
      ∫ y : ℝ, (Icc a₂ b₂).indicator (fun y => ∫ x in Icc a₁ b₁, dxConformal G (x, y)) y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ Icc a₂ b₂
    · rw [indicator_of_mem hy, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [indG, orbitRect]
      by_cases hx : x ∈ Icc a₁ b₁
      · have hxy : (x, y) ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := ⟨hx, hy⟩
        rw [indicator_of_mem hxy, indicator_of_mem hx]
      · have hnxy : (x, y) ∉ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := fun h => hx h.1
        rw [indicator_of_notMem hnxy, indicator_of_notMem hx]
    · rw [indicator_of_notMem hy]
      have hzero : (fun x : ℝ => indG (x, y)) = fun _ : ℝ => (0 : ℝ) := by
        funext x; dsimp only [indG, orbitRect]
        have hnxy : (x, y) ∉ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := fun h => hy h.2
        rw [indicator_of_notMem hnxy]
      rw [hzero]
      simp
  rw [houter, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h₂]
  refine intervalIntegral.integral_congr fun y hy => ?_
  have hyIcc : y ∈ Icc a₂ b₂ := by rwa [uIcc_of_le h₂] at hy
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h₁]
  have hderiv : ∀ x ∈ uIcc a₁ b₁,
      HasDerivAt (fun t : ℝ => G (t, y)) (dxConformal G (x, y)) x := by
    intro x hx
    have hxIcc : x ∈ Icc a₁ b₁ := by rwa [uIcc_of_le h₁] at hx
    have hmem : (x, y) ∈ U := hSub ⟨hxIcc, hyIcc⟩
    exact hasDerivAt_slice_first ((hG.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by decide))
  have hslice_cont : ContinuousOn (fun x : ℝ => dxConformal G (x, y)) (uIcc a₁ b₁) := by
    rw [uIcc_of_le h₁]
    exact hdx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx, hyIcc⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hslice_cont.intervalIntegrable)

/-- Integral of `∂_y G` over `[a₁, b₁] × [a₂, b₂]` equals `∫_{a₁}^{b₁} (G(x, b₂) - G(x, a₂)) dx`. -/
theorem rect_integral_dyConformal_eq_boundary
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {G : OrbitPlane → ℝ} (hG : ContDiffOn ℝ 1 G U) :
    (∫ p in orbitRect a₁ b₁ a₂ b₂, dyConformal G p) =
      ∫ x in a₁..b₁, (G (x, b₂) - G (x, a₂)) := by
  have hdy_cont : ContinuousOn (dyConformal G) (orbitRect a₁ b₁ a₂ b₂) :=
    (contDiffOn_dyConformal (k := 0) hO hG).continuousOn.mono hSub
  have hint : IntegrableOn (dyConformal G) (orbitRect a₁ b₁ a₂ b₂) volume :=
    hdy_cont.integrableOn_compact (orbitRect_isCompact a₁ b₁ a₂ b₂)
  unfold orbitRect at hint ⊢
  rw [Measure.volume_eq_prod ℝ ℝ] at hint ⊢
  rw [setIntegral_prod (dyConformal G) hint, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h₁]
  refine intervalIntegral.integral_congr fun x hx => ?_
  have hxIcc : x ∈ Icc a₁ b₁ := by rwa [uIcc_of_le h₁] at hx
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h₂]
  have hderiv : ∀ y ∈ uIcc a₂ b₂,
      HasDerivAt (fun t : ℝ => G (x, t)) (dyConformal G (x, y)) y := by
    intro y hy
    have hyIcc : y ∈ Icc a₂ b₂ := by rwa [uIcc_of_le h₂] at hy
    have hmem : (x, y) ∈ U := hSub ⟨hxIcc, hyIcc⟩
    exact hasDerivAt_slice_second ((hG.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by decide))
  have hslice_cont : ContinuousOn (fun y : ℝ => dyConformal G (x, y)) (uIcc a₂ b₂) := by
    rw [uIcc_of_le h₂]
    exact hdy_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨hxIcc, hy⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hslice_cont.intervalIntegrable)

/-- 2D Divergence Theorem on `[a₁, b₁] × [a₂, b₂]` for `weightedDivergence directions w F`
whenever the normal weighted fluxes `w₀ F₀` and `w₁ F₁` match (or vanish) on opposite sides. -/
theorem rect_weightedDivergence_integral_eq_zero
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {w F : Fin 2 → OrbitPlane → ℝ}
    (hwF₀ : ContDiffOn ℝ 1 (fun p => w 0 p * F 0 p) U)
    (hwF₁ : ContDiffOn ℝ 1 (fun p => w 1 p * F 1 p) U)
    (hBnd₀ : ∀ y ∈ Icc a₂ b₂, w 0 (b₁, y) * F 0 (b₁, y) = w 0 (a₁, y) * F 0 (a₁, y))
    (hBnd₁ : ∀ x ∈ Icc a₁ b₁, w 1 (x, b₂) * F 1 (x, b₂) = w 1 (x, a₂) * F 1 (x, a₂)) :
    (∫ p in orbitRect a₁ b₁ a₂ b₂, weightedDivergence directions w F p) = 0 := by
  let G₀ : OrbitPlane → ℝ := fun p => w 0 p * F 0 p
  let G₁ : OrbitPlane → ℝ := fun p => w 1 p * F 1 p
  have hdiv_eq : ∀ p : OrbitPlane,
      weightedDivergence directions w F p = dxConformal G₀ p + dyConformal G₁ p := by
    intro p
    unfold weightedDivergence dxConformal dyConformal G₀ G₁
    rw [Fin.sum_univ_two]
    rfl
  have hc₀ : ContinuousOn (dxConformal G₀) (orbitRect a₁ b₁ a₂ b₂) :=
    (contDiffOn_dxConformal (k := 0) hO hwF₀).continuousOn.mono hSub
  have hc₁ : ContinuousOn (dyConformal G₁) (orbitRect a₁ b₁ a₂ b₂) :=
    (contDiffOn_dyConformal (k := 0) hO hwF₁).continuousOn.mono hSub
  have hi₀ : IntegrableOn (dxConformal G₀) (orbitRect a₁ b₁ a₂ b₂) volume :=
    hc₀.integrableOn_compact (orbitRect_isCompact a₁ b₁ a₂ b₂)
  have hi₁ : IntegrableOn (dyConformal G₁) (orbitRect a₁ b₁ a₂ b₂) volume :=
    hc₁.integrableOn_compact (orbitRect_isCompact a₁ b₁ a₂ b₂)
  simp_rw [hdiv_eq]
  rw [integral_add hi₀ hi₁,
    rect_integral_dxConformal_eq_boundary h₁ h₂ hO hSub hwF₀,
    rect_integral_dyConformal_eq_boundary h₁ h₂ hO hSub hwF₁]
  have hI₀ : (∫ y in a₂..b₂, (G₀ (b₁, y) - G₀ (a₁, y))) = ∫ _ in a₂..b₂, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le h₂] at hy
    exact sub_eq_zero.mpr (hBnd₀ y hy)
  have hI₁ : (∫ x in a₁..b₁, (G₁ (x, b₂) - G₁ (x, a₂))) = ∫ _ in a₁..b₁, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le h₁] at hx
    exact sub_eq_zero.mpr (hBnd₁ x hx)
  rw [hI₀, hI₁, intervalIntegral.integral_zero, intervalIntegral.integral_zero, add_zero]

/-- Any continuous nonnegative function on `[a₁, b₁] × [a₂, b₂]` (`a₁ < b₁`, `a₂ < b₂`)
whose integral over the rectangle vanishes is identically zero at every point of
the closed rectangle (including the boundary). -/
theorem nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {H : OrbitPlane → ℝ}
    (hCont : ContinuousOn H (orbitRect a₁ b₁ a₂ b₂))
    (hNonneg : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, 0 ≤ H p)
    (hInt : (∫ p in orbitRect a₁ b₁ a₂ b₂, H p) = 0) :
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, H p = 0 := by
  have hint : IntegrableOn H (orbitRect a₁ b₁ a₂ b₂) volume :=
    hCont.integrableOn_compact (orbitRect_isCompact a₁ b₁ a₂ b₂)
  have hae : H =ᵐ[volume.restrict (orbitRect a₁ b₁ a₂ b₂)] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hint).mp hInt
    exact (ae_restrict_iff' (orbitRect_measurableSet a₁ b₁ a₂ b₂)).mpr
      (Filter.Eventually.of_forall hNonneg)
  intro p hp
  by_contra hne
  have hpos : 0 < H p := lt_of_le_of_ne (hNonneg p hp) (Ne.symm hne)
  rcases Metric.continuousWithinAt_iff.mp (hCont p hp) (H p / 2) (half_pos hpos) with
    ⟨ε, hε, hball⟩
  let δ₁ : ℝ := min ((b₁ - a₁) / 3) (ε / 3)
  let δ₂ : ℝ := min ((b₂ - a₂) / 3) (ε / 3)
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hδ₂ : 0 < δ₂ := lt_min (by linarith) (by linarith)
  let qx : ℝ := if p.1 ≤ (a₁ + b₁) / 2 then p.1 + δ₁ else p.1 - δ₁
  let qy : ℝ := if p.2 ≤ (a₂ + b₂) / 2 then p.2 + δ₂ else p.2 - δ₂
  let W : Set OrbitPlane := Metric.ball p ε ∩ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
  have hWopen : IsOpen W := Metric.isOpen_ball.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hWsub : W ⊆ orbitRect a₁ b₁ a₂ b₂ := fun q hq =>
    ⟨Ioo_subset_Icc_self hq.2.1, Ioo_subset_Icc_self hq.2.2⟩
  have hWne : W.Nonempty := by
    refine ⟨(qx, qy), ?_, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · dsimp only [qx, Real.dist_eq]
        split_ifs <;> simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_of_pos hδ₁,
          abs_neg] <;> linarith [min_le_right ((b₁ - a₁) / 3) (ε / 3)]
      · dsimp only [qy, Real.dist_eq]
        split_ifs <;> simp only [add_sub_cancel_left, sub_sub_cancel_left, abs_of_pos hδ₂,
          abs_neg] <;> linarith [min_le_right ((b₂ - a₂) / 3) (ε / 3)]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · dsimp only [qx]; split_ifs with h
        · linarith [hp.1.1]
        · linarith [min_le_left ((b₁ - a₁) / 3) (ε / 3)]
      · dsimp only [qx]; split_ifs with h
        · linarith [min_le_left ((b₁ - a₁) / 3) (ε / 3)]
        · linarith [hp.1.2]
      · dsimp only [qy]; split_ifs with h
        · linarith [hp.2.1]
        · linarith [min_le_left ((b₂ - a₂) / 3) (ε / 3)]
      · dsimp only [qy]; split_ifs with h
        · linarith [min_le_left ((b₂ - a₂) / 3) (ε / 3)]
        · linarith [hp.2.2]
  have hWmeas : 0 < volume W := hWopen.measure_pos volume hWne
  have haeW : ∀ᵐ q ∂volume, q ∈ W → H q = 0 := by
    have h1 := (ae_restrict_iff' (orbitRect_measurableSet a₁ b₁ a₂ b₂)).mp hae
    filter_upwards [h1] with q hq hqW
    exact hq (hWsub hqW)
  have hzero_exists : ∃ q ∈ W, H q = 0 := by
    by_contra hall
    push Not at hall
    have hsub : W ⊆ {q | ¬(q ∈ W → H q = 0)} := fun q hqW himp => hall q hqW (himp hqW)
    have hnull : volume {q | ¬(q ∈ W → H q = 0)} = 0 := ae_iff.mp haeW
    exact hWmeas.ne' (measure_mono_null hsub hnull)
  rcases hzero_exists with ⟨q, hqW, hHq0⟩
  have hdist := hball (hWsub hqW) (Metric.mem_ball.mp hqW.1)
  rw [Real.dist_eq, hHq0, zero_sub, abs_neg, abs_of_pos hpos] at hdist
  linarith

/-- Integral of `conformalLaplacian μ f` over `[a₁, b₁] × [a₂, b₂]` vanishes whenever
the normal derivatives `∂_x f` and `∂_y f` match (or vanish by `ℤ₂ × ℤ₂` Neumann parity)
on opposite edges. -/
theorem rect_conformalLaplacian_integral_eq_zero
    (μ : ℝ) {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {f : OrbitPlane → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hNx : ∀ y ∈ Icc a₂ b₂, dxConformal f (b₁, y) = dxConformal f (a₁, y))
    (hNy : ∀ x ∈ Icc a₁ b₁, dyConformal f (x, b₂) = dyConformal f (x, a₂)) :
    (∫ p in orbitRect a₁ b₁ a₂ b₂, conformalLaplacian μ f p) = 0 := by
  let w : Fin 2 → OrbitPlane → ℝ
    | 0 => fun _ => μ⁻¹ ^ 2
    | 1 => fun _ => 1
  let F : Fin 2 → OrbitPlane → ℝ
    | 0 => dxConformal f
    | 1 => dyConformal f
  have hdx1 : ContDiffOn ℝ 1 (dxConformal f) U := contDiffOn_dxConformal (k := 1) hO hf
  have hdy1 : ContDiffOn ℝ 1 (dyConformal f) U := contDiffOn_dyConformal (k := 1) hO hf
  have hwF₀ : ContDiffOn ℝ 1 (fun p => w 0 p * F 0 p) U := contDiffOn_const.mul hdx1
  have hwF₁ : ContDiffOn ℝ 1 (fun p => w 1 p * F 1 p) U := contDiffOn_const.mul hdy1
  have hcongr : EqOn (conformalLaplacian μ f) (weightedDivergence directions w F)
      (orbitRect a₁ b₁ a₂ b₂) := by
    intro p hp
    have hpU : p ∈ U := hSub hp
    unfold conformalLaplacian weightedDivergence dxConformal dyConformal w F
    rw [Fin.sum_univ_two]
    simp only [smul_eq_mul, one_mul]
    have hd : DifferentiableAt ℝ (dxConformal f) p :=
      (hdx1.contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    change μ⁻¹ ^ 2 * directional (directions 0) (dxConformal f) p +
        directional (directions 1) (dyConformal f) p =
      directional (directions 0) (fun q => μ⁻¹ ^ 2 * dxConformal f q) p +
        directional (directions 1) (dyConformal f) p
    rw [directional_mul_real (directions 0) (differentiableAt_const _) hd, directional_const]
    ring
  rw [setIntegral_congr_fun (orbitRect_measurableSet a₁ b₁ a₂ b₂) hcongr]
  exact rect_weightedDivergence_integral_eq_zero h₁ h₂ hO hSub hwF₀ hwF₁
    (fun y hy => by dsimp only [w, F]; rw [hNx y hy])
    (fun x hx => by dsimp only [w, F]; rw [hNy x hx])

/-- Any `C²` function `f` on `[a₁, b₁] × [a₂, b₂]` (`a₁ < b₁`, `a₂ < b₂`) solving
`conformalLaplacian μ f = 0` (`0 < μ`) with homogeneous Neumann boundary conditions
`∂_x f = 0` on `{a₁, b₁}` and `∂_y f = 0` on `{a₂, b₂}` has vanishing gradient
`∂_x f ≡ 0`, `∂_y f ≡ 0` and is globally constant on `[a₁, b₁] × [a₂, b₂]`. -/
theorem rect_neumann_harmonic_const
    {μ a₁ b₁ a₂ b₂ : ℝ} (hμ : 0 < μ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {U : Set OrbitPlane} (hO : IsOpen U) (hSub : orbitRect a₁ b₁ a₂ b₂ ⊆ U)
    {f : OrbitPlane → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hLap : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, conformalLaplacian μ f p = 0)
    (hNx : ∀ y ∈ Icc a₂ b₂, dxConformal f (a₁, y) = 0 ∧ dxConformal f (b₁, y) = 0)
    (hNy : ∀ x ∈ Icc a₁ b₁, dyConformal f (x, a₂) = 0 ∧ dyConformal f (x, b₂) = 0) :
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, dxConformal f p = 0 ∧ dyConformal f p = 0) ∧
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, ∀ q ∈ orbitRect a₁ b₁ a₂ b₂, f p = f q) := by
  let w : Fin 2 → OrbitPlane → ℝ
    | 0 => fun _ => μ⁻¹ ^ 2
    | 1 => fun _ => 1
  let F : Fin 2 → OrbitPlane → ℝ
    | 0 => fun p => f p * dxConformal f p
    | 1 => fun p => f p * dyConformal f p
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_num)
  have hdx1 : ContDiffOn ℝ 1 (dxConformal f) U := contDiffOn_dxConformal (k := 1) hO hf
  have hdy1 : ContDiffOn ℝ 1 (dyConformal f) U := contDiffOn_dyConformal (k := 1) hO hf
  have hwF₀ : ContDiffOn ℝ 1 (fun p => w 0 p * F 0 p) U := contDiffOn_const.mul (hf1.mul hdx1)
  have hwF₁ : ContDiffOn ℝ 1 (fun p => w 1 p * F 1 p) U := contDiffOn_const.mul (hf1.mul hdy1)
  have hInt0 := rect_weightedDivergence_integral_eq_zero h₁.le h₂.le hO hSub hwF₀ hwF₁
    (fun y hy => by dsimp only [w, F]; rw [(hNx y hy).1, (hNx y hy).2]; ring)
    (fun x hx => by dsimp only [w, F]; rw [(hNy x hx).1, (hNy x hx).2]; ring)
  have hdiv_energy : EqOn (weightedDivergence directions w F) (conformalDot μ f f)
      (orbitRect a₁ b₁ a₂ b₂) := by
    intro p hp
    have hpU : p ∈ U := hSub hp
    have hfd : DifferentiableAt ℝ f p := (hf1.contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    have hdxd : DifferentiableAt ℝ (dxConformal f) p :=
      (hdx1.contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    have hdyd : DifferentiableAt ℝ (dyConformal f) p :=
      (hdy1.contDiffAt (hO.mem_nhds hpU)).differentiableAt (by decide)
    unfold weightedDivergence conformalDot w F
    rw [Fin.sum_univ_two]
    simp only [smul_eq_mul, one_mul]
    change directional (directions 0) (fun q => μ⁻¹ ^ 2 * (f q * dxConformal f q)) p +
        directional (directions 1) (fun q => f q * dyConformal f q) p = _
    have hmulx : DifferentiableAt ℝ (fun q => f q * dxConformal f q) p := hfd.fun_mul hdxd
    rw [directional_mul_real (directions 0) (differentiableAt_const _) hmulx,
      directional_const, zero_mul, zero_add,
      directional_mul_real (directions 0) hfd hdxd,
      directional_mul_real (directions 1) hfd hdyd]
    have hL := hLap p hp
    unfold conformalLaplacian at hL
    unfold dxConformal dyConformal at hL ⊢
    have hLf : f p * (μ⁻¹ ^ 2 * directional (directions 0) (directional (directions 0) f) p +
        directional (directions 1) (directional (directions 1) f) p) = f p * 0 :=
      congrArg (fun t => f p * t) hL
    linarith
  rw [setIntegral_congr_fun (orbitRect_measurableSet a₁ b₁ a₂ b₂) hdiv_energy] at hInt0
  have hE_cont : ContinuousOn (conformalDot μ f f) (orbitRect a₁ b₁ a₂ b₂) := by
    unfold conformalDot
    have hcx := (contDiffOn_dxConformal (k := 0) hO hf1).continuousOn.mono hSub
    have hcy := (contDiffOn_dyConformal (k := 0) hO hf1).continuousOn.mono hSub
    exact (continuousOn_const.mul (hcx.mul hcx)).add (hcy.mul hcy)
  have hE_nonneg : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, 0 ≤ conformalDot μ f f p := by
    intro p _
    unfold conformalDot
    have h1 : 0 ≤ μ⁻¹ ^ 2 * (dxConformal f p * dxConformal f p) :=
      mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    have h2 : 0 ≤ dyConformal f p * dyConformal f p := mul_self_nonneg _
    linarith
  have hE_zero := nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero h₁ h₂ hE_cont hE_nonneg hInt0
  have hgrad : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, dxConformal f p = 0 ∧ dyConformal f p = 0 := by
    intro p hp
    have hz := hE_zero p hp
    unfold conformalDot at hz
    have hμpos : 0 < μ⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hμ)
    have hx2 : 0 ≤ dxConformal f p * dxConformal f p := mul_self_nonneg _
    have hy2 : 0 ≤ dyConformal f p * dyConformal f p := mul_self_nonneg _
    have hmx : 0 ≤ μ⁻¹ ^ 2 * (dxConformal f p * dxConformal f p) := mul_nonneg hμpos.le hx2
    have hx0 : dxConformal f p * dxConformal f p = 0 := by nlinarith
    have hy0 : dyConformal f p * dyConformal f p = 0 := by nlinarith
    exact ⟨mul_self_eq_zero.mp hx0, mul_self_eq_zero.mp hy0⟩
  refine ⟨hgrad, fun p hp q hq => ?_⟩
  have hstep_x (x₁ x₂ y : ℝ) (hx₁ : x₁ ∈ Icc a₁ b₁) (hx₂ : x₂ ∈ Icc a₁ b₁)
      (hy : y ∈ Icc a₂ b₂) : f (x₂, y) = f (x₁, y) := by
    have hderiv : ∀ x ∈ uIcc x₁ x₂, HasDerivAt (fun t => f (t, y)) 0 x := by
      intro x hx
      have hxIcc : x ∈ Icc a₁ b₁ := uIcc_subset_Icc hx₁ hx₂ hx
      have hd := hasDerivAt_slice_first
        ((hf1.contDiffAt (hO.mem_nhds (hSub ⟨hxIcc, hy⟩))).differentiableAt (by decide))
      rw [(hgrad (x, y) ⟨hxIcc, hy⟩).1] at hd
      exact hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hstep_y (x y₁ y₂ : ℝ) (hx : x ∈ Icc a₁ b₁)
      (hy₁ : y₁ ∈ Icc a₂ b₂) (hy₂ : y₂ ∈ Icc a₂ b₂) : f (x, y₂) = f (x, y₁) := by
    have hderiv : ∀ y ∈ uIcc y₁ y₂, HasDerivAt (fun t => f (x, t)) 0 y := by
      intro y hy
      have hyIcc : y ∈ Icc a₂ b₂ := uIcc_subset_Icc hy₁ hy₂ hy
      have hd := hasDerivAt_slice_second
        ((hf1.contDiffAt (hO.mem_nhds (hSub ⟨hx, hyIcc⟩))).differentiableAt (by decide))
      rw [(hgrad (x, y) ⟨hx, hyIcc⟩).2] at hd
      exact hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  calc
    f p = f (p.1, p.2) := rfl
    _ = f (q.1, p.2) := (hstep_x p.1 q.1 p.2 hp.1 hq.1 hp.2).symm
    _ = f (q.1, q.2) := (hstep_y q.1 p.2 q.2 hq.1 hp.2 hq.2).symm
    _ = f q := rfl

end TruthMines.Results.KerrDeSitterUniqueness
end
