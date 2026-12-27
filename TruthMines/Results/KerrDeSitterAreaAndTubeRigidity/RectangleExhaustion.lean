module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.ProlateRegularity
public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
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


/-! # Interior rectangle exhaustion for ordinary Cartesian divergences -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-- Closed orbit rectangle `[a₁, b₁] × [a₂, b₂]` in `OrbitPlane = ℝ × ℝ`. -/
def orbitRect (a₁ b₁ a₂ b₂ : ℝ) : Set OrbitPlane :=
  Icc a₁ b₁ ×ˢ Icc a₂ b₂

/-- Boundary normal flux integral of a 2D weighted vector field `(w 0 * F 0, w 1 * F 1)`
around the shrunk compact subrectangle `[a₁ + δ, b₁ - δ] × [a₂ + δ, b₂ - δ]`. -/
def shrunkRectBoundaryFlux
    (a₁ b₁ a₂ b₂ : ℝ) (w F : Fin 2 → OrbitPlane → ℝ) (δ : ℝ) : ℝ :=
  (∫ y in (a₂ + δ)..(b₂ - δ),
    (w 0 (b₁ - δ, y) * F 0 (b₁ - δ, y) - w 0 (a₁ + δ, y) * F 0 (a₁ + δ, y))) +
  (∫ x in (a₁ + δ)..(b₁ - δ),
    (w 1 (x, b₂ - δ) * F 1 (x, b₂ - δ) - w 1 (x, a₂ + δ) * F 1 (x, a₂ + δ)))

abbrev dxConformal (f : OrbitPlane → ℝ) := directional (directions 0) f
abbrev dyConformal (f : OrbitPlane → ℝ) := directional (directions 1) f
theorem orbitRect_isCompact (a₁ b₁ a₂ b₂ : ℝ) : IsCompact (orbitRect a₁ b₁ a₂ b₂) :=
  isCompact_Icc.prod isCompact_Icc

theorem orbitRect_measurableSet (a₁ b₁ a₂ b₂ : ℝ) : MeasurableSet (orbitRect a₁ b₁ a₂ b₂) :=
  measurableSet_Icc.prod measurableSet_Icc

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
  have dense : orbitRect a₁ b₁ a₂ b₂ ⊆ closure (interior (orbitRect a₁ b₁ a₂ b₂)) := by
    simp only [orbitRect, interior_prod_eq, closure_prod_eq, closure_interior_Icc h₁.ne,
      closure_interior_Icc h₂.ne,Subset.rfl]
  exact fun p hp => Measure.eqOn_of_ae_eq hae hCont continuousOn_const dense hp

/-- 2D Divergence Theorem on `[a₁ + δ, b₁ - δ] × [a₂ + δ, b₂ - δ]` with explicit boundary flux. -/
theorem shrunkRect_weightedDivergence_integral_eq_flux
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (hδ₀ : 0 < δ) (h₁ : a₁ + δ ≤ b₁ - δ) (h₂ : a₂ + δ ≤ b₂ - δ)
    {w F : Fin 2 → OrbitPlane → ℝ}
    (hwF₀ : ContDiffOn ℝ 1 (fun p => w 0 p * F 0 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hwF₁ : ContDiffOn ℝ 1 (fun p => w 1 p * F 1 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) :
    (∫ p in orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ),
      weightedDivergence directions w F p) =
      shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F δ := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hSub : orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ) ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  let G₀ : OrbitPlane → ℝ := fun p => w 0 p * F 0 p
  let G₁ : OrbitPlane → ℝ := fun p => w 1 p * F 1 p
  have hdiv_eq : ∀ p : OrbitPlane,
      weightedDivergence directions w F p = dxConformal G₀ p + dyConformal G₁ p := by
    intro p; unfold weightedDivergence dxConformal dyConformal G₀ G₁; rw [Fin.sum_univ_two]; rfl
  have hi₀ : IntegrableOn (dxConformal G₀) (orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)) volume :=
    ((contDiffOn_dxConformal (k := 0) hO hwF₀).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact _ _ _ _)
  have hi₁ : IntegrableOn (dyConformal G₁) (orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)) volume :=
    ((contDiffOn_dyConformal (k := 0) hO hwF₁).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact _ _ _ _)
  let lo : OrbitPlane := (a₁+δ,a₂+δ)
  let hi : OrbitPlane := (b₁-δ,b₂-δ)
  have box : Icc lo hi = orbitRect lo.1 hi.1 lo.2 hi.2 := Icc_prod_eq _ _
  have sub : Icc lo hi ⊆ U := by rw [box]; exact hSub
  have inside : Ioo lo.1 hi.1 ×ˢ Ioo lo.2 hi.2 ⊆ Icc lo hi := by
    rw [box]; exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have smooth₀ : ∀ p ∈ Ioo lo.1 hi.1 ×ˢ Ioo lo.2 hi.2, HasFDerivAt G₀ (fderiv ℝ G₀ p) p :=
    fun p hp => ((hwF₀.contDiffAt (hO.mem_nhds (sub (inside hp)))).differentiableAt (by decide)).hasFDerivAt
  have smooth₁ : ∀ p ∈ Ioo lo.1 hi.1 ×ˢ Ioo lo.2 hi.2, HasFDerivAt G₁ (fderiv ℝ G₁ p) p :=
    fun p hp => ((hwF₁.contDiffAt (hO.mem_nhds (sub (inside hp)))).differentiableAt (by decide)).hasFDerivAt
  have div := integral_divergence_prod_Icc_of_hasFDerivAt_of_le G₀ G₁ (fderiv ℝ G₀)
    (fderiv ℝ G₁) lo hi ⟨h₁,h₂⟩ (hwF₀.continuousOn.mono sub) (hwF₁.continuousOn.mono sub)
    smooth₀ smooth₁ (by rw [box]; exact hi₀.add hi₁)
  have vert (x : ℝ) (hx : x∈Icc lo.1 hi.1) :
      IntervalIntegrable (fun y => G₀ (x,y)) volume lo.2 hi.2 :=
    ContinuousOn.intervalIntegrable_of_Icc h₂ ((hwF₀.continuousOn.mono hSub).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩))
  have horiz (y : ℝ) (hy : y∈Icc lo.2 hi.2) :
      IntervalIntegrable (fun x => G₁ (x,y)) volume lo.1 hi.1 :=
    ContinuousOn.intervalIntegrable_of_Icc h₁ ((hwF₁.continuousOn.mono hSub).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hy⟩))
  rw [box] at div
  simp_rw [hdiv_eq]
  change (∫ p in orbitRect lo.1 hi.1 lo.2 hi.2, fderiv ℝ G₀ p (1,0) + fderiv ℝ G₁ p (0,1)) =
    (∫ y in lo.2..hi.2, G₀ (hi.1,y)-G₀ (lo.1,y)) +
    (∫ x in lo.1..hi.1, G₁ (x,hi.2)-G₁ (x,lo.2))
  rw [div,intervalIntegral.integral_sub (vert _ (right_mem_Icc.mpr h₁))
    (vert _ (left_mem_Icc.mpr h₁)),intervalIntegral.integral_sub (horiz _ (right_mem_Icc.mpr h₂))
    (horiz _ (left_mem_Icc.mpr h₂))]
  abel

/-- Exhaustion vanishing principle on `(a₁, b₁) × (a₂, b₂)`:
Any continuous nonnegative divergence `weightedDivergence directions w F ≥ 0` on
`Ioo a₁ b₁ ×ˢ Ioo a₂ b₂` whose shrunk-rectangle boundary flux tends to `0` along `δ → 0⁺`
vanishes identically at every interior point `p ∈ (a₁, b₁) × (a₂, b₂)`. -/
theorem nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    {a₁ b₁ a₂ b₂ : ℝ}
    {w F : Fin 2 → OrbitPlane → ℝ}
    (hwF₀ : ContDiffOn ℝ 1 (fun p => w 0 p * F 0 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hwF₁ : ContDiffOn ℝ 1 (fun p => w 1 p * F 1 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hNonneg : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 ≤ weightedDivergence directions w F p)
    (hFlux : Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F) (𝓝[>] 0) (𝓝 0)) :
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, weightedDivergence directions w F p = 0 := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let H : OrbitPlane → ℝ := weightedDivergence directions w F
  have hH_cont : ContinuousOn H U := by
    have hdiv_eq : H = fun p =>
        dxConformal (fun q => w 0 q * F 0 q) p + dyConformal (fun q => w 1 q * F 1 q) p := by
      funext p; unfold H weightedDivergence dxConformal dyConformal; rw [Fin.sum_univ_two]; rfl
    rw [hdiv_eq]
    exact (contDiffOn_dxConformal (k := 0) hO hwF₀).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO hwF₁).continuousOn
  intro p hp
  let δ₀ : ℝ := min (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)) / 2
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    have hx1 : 0 < p.1 - a₁ := sub_pos.mpr hp.1.1
    have hx2 : 0 < b₁ - p.1 := sub_pos.mpr hp.1.2
    have hy1 : 0 < p.2 - a₂ := sub_pos.mpr hp.2.1
    have hy2 : 0 < b₂ - p.2 := sub_pos.mpr hp.2.2
    exact half_pos (lt_min (lt_min hx1 hx2) (lt_min hy1 hy2))
  have hδ₀_le_x1 : 2 * δ₀ ≤ p.1 - a₁ := by
    dsimp only [δ₀]
    linarith [min_le_left (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_left (p.1 - a₁) (b₁ - p.1)]
  have hδ₀_le_x2 : 2 * δ₀ ≤ b₁ - p.1 := by
    dsimp only [δ₀]
    linarith [min_le_left (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_right (p.1 - a₁) (b₁ - p.1)]
  have hδ₀_le_y1 : 2 * δ₀ ≤ p.2 - a₂ := by
    dsimp only [δ₀]
    linarith [min_le_right (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_left (p.2 - a₂) (b₂ - p.2)]
  have hδ₀_le_y2 : 2 * δ₀ ≤ b₂ - p.2 := by
    dsimp only [δ₀]
    linarith [min_le_right (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_right (p.2 - a₂) (b₂ - p.2)]
  let R₀ := orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀)
  have h₁₀ : a₁ + δ₀ < b₁ - δ₀ := by linarith
  have h₂₀ : a₂ + δ₀ < b₂ - δ₀ := by linarith
  have hpR₀ : p ∈ R₀ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hR₀_sub : R₀ ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hIntR₀_zero : (∫ q in R₀, H q) = 0 := by
    have hnn : 0 ≤ ∫ q in R₀, H q :=
      setIntegral_nonneg (orbitRect_measurableSet _ _ _ _) (fun q hq => hNonneg q (hR₀_sub hq))
    refine le_antisymm ?_ hnn
    by_contra hpos
    push Not at hpos
    rcases Metric.tendsto_nhds.mp hFlux ((∫ q in R₀, H q) / 2) (half_pos hpos) with hEv
    have hEv' := eventually_nhdsWithin_iff.mp hEv
    rcases Metric.eventually_nhds_iff.mp hEv' with ⟨η, hη, hBall⟩
    let δ : ℝ := min δ₀ (η / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hη)
    have hδ_le : δ ≤ δ₀ := min_le_left _ _
    have hδ_dist : dist δ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      linarith [min_le_right δ₀ (η / 2)]
    have hFlux_lt := hBall hδ_dist hδ_pos
    rw [Real.dist_eq, sub_zero] at hFlux_lt
    let Rδ := orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)
    have hR₀_sub_Rδ : R₀ ⊆ Rδ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hRδ_sub : Rδ ⊆ U := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hRδ_int : IntegrableOn H Rδ volume :=
      (hH_cont.mono hRδ_sub).integrableOn_compact (orbitRect_isCompact _ _ _ _)
    have hmono : (∫ q in R₀, H q) ≤ ∫ q in Rδ, H q := by
      refine setIntegral_mono_set hRδ_int ?_ hR₀_sub_Rδ.eventuallyLE
      exact (ae_restrict_iff' (orbitRect_measurableSet _ _ _ _)).mpr
        (Filter.Eventually.of_forall fun q hq => hNonneg q (hRδ_sub hq))
    have hdiv_eq := shrunkRect_weightedDivergence_integral_eq_flux hδ_pos
      (by linarith) (by linarith) hwF₀ hwF₁
    change (∫ q in Rδ, H q) = shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F δ at hdiv_eq
    rw [hdiv_eq] at hmono
    have habs := le_abs_self (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F δ)
    linarith
  exact nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero h₁₀ h₂₀
    (hH_cont.mono hR₀_sub) (fun q hq => hNonneg q (hR₀_sub hq)) hIntR₀_zero p hpR₀


end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
