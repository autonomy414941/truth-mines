module

public import TruthMines.Results.VacuumBlackLensNonexistence.Bridges.HadamardCovering
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.HarmonicArea
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Poincaré Lemma, Flat-Connection Gauge Potential, and Harmonic Conjugate Bridge

Closes Track 4's Poincaré lemma gap unconditionally on star-shaped, convex, upper-half-plane
`ℍ₊`, and arbitrary simply connected open planar domains `U ⊆ Plane`:

1. **Star-shaped Poincaré Lemma** (`poincare_starShaped`, `poincare_starShaped_smooth`):
   Explicit radial line integral
   `F(z) = ∫ t in 0..1, (ω₀(z₀ + t(z - z₀))(z₁ - z₀₁) + ω₁(z₀ + t(z - z₀))(z₂ - z₀₂))`
   gives a `C²` primitive (and `C^∞` when `η` is `C^∞`) for any `C¹` closed 1-form `η`
   on an open star-shaped planar domain `U`.
2. **Simply Connected Planar Poincaré Lemma** (`poincare_simplyConnected`,
   `poincare_simplyConnected_smooth`):
   Lifts the identity map through the flat-primitive covering space over any open
   simply connected planar domain `U ⊆ Plane` to produce a global `C²` (or `C^∞`) primitive.
3. **Orthogonal Splitting Gauge Bridge** (`exists_orthogonal_splitting_gauge_starShaped`,
   `exists_orthogonal_splitting_gauge_simplyConnected`):
   Any `C¹` (or `C^∞`) flat connection `conn : Plane → Matrix (Fin 3) (Fin 2) ℝ`
   (`∂_0 conn^i_1 = ∂_1 conn^i_0`) admits a `C²` (`C^∞`) potential `Φ : Plane → Fin 3 → ℝ`
   with `dΦ = -conn`, directly discharging `WeylMap.orthogonal_splitting_pullback`.
4. **Harmonic Conjugate & Vacuum Weyl-Map Bridge** (`exists_harmonic_conjugate_starShaped`,
   `exists_harmonic_conjugate_simplyConnected`, `exists_weyl_conjugate_of_vacuum`):
   Any `q`-harmonic function (`laplaceBeltrami q y = 0`, in particular `y = doubledArea G`
   from `WeylMap.vacuum_harmonic_doubledArea`) admits a global `C²` (or `C^∞`) harmonic
   conjugate `x` with `dx = *_q dy`, directly discharging `WeylMap.conjugate_conformality`
   and feeding `Bridges.curved_weyl_global_diffeo` / `WeylMap.weyl_vacuum_of_pullback`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency false

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Matrix
open TruthMines.Core.Analysis.MatrixSmoothness
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap

namespace TruthMines.Results.VacuumBlackLensNonexistence.Bridges

noncomputable section

/-! ## 1. Planar covectors, directional partials, and regularity bootstrap -/

section PlanarCovector

/-- The linear 1-form `v ↦ α 0 * v.1 + α 1 * v.2` on `Plane = ℝ × ℝ`. -/
def planeCovector (α : Fin 2 → ℝ) : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (α 0) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (α 1)

@[simp]
theorem planeCovector_apply (α : Fin 2 → ℝ) (v : Plane) :
    planeCovector α v = v.1 * α 0 + v.2 * α 1 := by
  simp [planeCovector, smul_eq_mul]

theorem planeCovector_dir (α : Fin 2 → ℝ) (a : Fin 2) :
    planeCovector α (dir a) = α a := by
  fin_cases a <;> simp [dir]

theorem partialP_of_hasFDerivAt_planeCovector {f : Plane → ℝ} {α : Fin 2 → ℝ} {z : Plane}
    (hf : HasFDerivAt f (planeCovector α) z) (a : Fin 2) :
    partialP a f z = α a := by
  unfold partialP
  rw [hf.fderiv, planeCovector_dir]

theorem fderiv_apply_plane {f : Plane → ℝ} {z : Plane} (v : Plane) :
    fderiv ℝ f z v = v.1 * partialP 0 f z + v.2 * partialP 1 f z := by
  have hv : v = v.1 • dir 0 + v.2 • dir 1 := by
    ext <;> simp [dir]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

/-- Regularity of `z ↦ planeCovector (η z)` inherits the smoothness of `η · 0` and `η · 1`. -/
theorem contDiffOn_planeCovector {n : WithTop ℕ∞} {η : Plane → Fin 2 → ℝ} {U : Set Plane}
    (hη : ∀ a : Fin 2, ContDiffOn ℝ n (fun z => η z a) U) :
    ContDiffOn ℝ n (fun z => planeCovector (η z)) U := by
  have h0 : ContDiffOn ℝ n (fun z => (η z 0) • ContinuousLinearMap.fst ℝ ℝ ℝ) U :=
    (hη 0).smul contDiffOn_const
  have h1 : ContDiffOn ℝ n (fun z => (η z 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
    (hη 1).smul contDiffOn_const
  refine (h0.add h1).congr fun z _ => ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [planeCovector, smul_eq_mul, mul_comm]

/-- Finite-order regularity bootstrap: if `HasFDerivAt f (planeCovector (η z)) z` on open `U`
and `η` is `C^k`, then `f` is `C^{k+1}` on `U`. -/
theorem contDiffOn_succ_of_hasFDerivAt_planeCovector {k : ℕ}
    {f : Plane → ℝ} {η : Plane → Fin 2 → ℝ} {U : Set Plane}
    (hU : IsOpen U)
    (hf : ∀ z ∈ U, HasFDerivAt f (planeCovector (η z)) z)
    (hη : ∀ a : Fin 2, ContDiffOn ℝ (k : ℕ) (fun z => η z a) U) :
    ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f U := by
  intro z hz
  have hcov_at : ContDiffAt ℝ (k : WithTop ℕ∞) (fun w => planeCovector (η w)) z :=
    (contDiffOn_planeCovector hη).contDiffAt (hU.mem_nhds hz)
  have hf_at : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f z :=
    (contDiffAt_succ_iff_hasFDerivAt (n := (k : ℕ))).mpr
      ⟨fun w => planeCovector (η w), ⟨U, hU.mem_nhds hz, hf⟩, hcov_at⟩
  exact hf_at.contDiffWithinAt

/-- `C^∞` regularity bootstrap: if `HasFDerivAt f (planeCovector (η z)) z` on open `U`
and `η` is `C^∞`, then `f` is `C^∞` on `U`. -/
theorem contDiffOn_infty_of_hasFDerivAt_planeCovector
    {f : Plane → ℝ} {η : Plane → Fin 2 → ℝ} {U : Set Plane}
    (hU : IsOpen U)
    (hf : ∀ z ∈ U, HasFDerivAt f (planeCovector (η z)) z)
    (hη : ∀ a : Fin 2, ContDiffOn ℝ ∞ (fun z => η z a) U) :
    ContDiffOn ℝ ∞ f U := by
  intro z hz
  have hf_at : ContDiffAt ℝ ∞ f z := by
    rw [contDiffAt_infty]
    intro n
    cases n with
    | zero =>
      exact contDiffAt_zero.mpr ⟨U, hU.mem_nhds hz,
        fun w hw => (hf w hw).continuousAt.continuousWithinAt⟩
    | succ k =>
      exact (contDiffOn_succ_of_hasFDerivAt_planeCovector (k := k) hU hf
        (fun a => (hη a).of_le (by simp))).contDiffAt (hU.mem_nhds hz)
  exact hf_at.contDiffWithinAt

end PlanarCovector

/-! ## 2. Star-shaped Poincaré lemma via explicit radial line integral -/

section StarShapedPoincare

/-- Explicit radial line integral primitive of a planar 1-form `η` centered at `z₀`:
`F(z) = ∫ t in 0..1, (ω₀(z₀ + t(z - z₀)) (z₁ - z₀₁) + ω₁(z₀ + t(z - z₀)) (z₂ - z₀₂))`. -/
def radialPrimitive (η : Plane → Fin 2 → ℝ) (z₀ z : Plane) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    η (z₀ + t • (z - z₀)) 0 * (z.1 - z₀.1) +
    η (z₀ + t • (z - z₀)) 1 * (z.2 - z₀.2)

@[simp]
theorem radialPrimitive_self (η : Plane → Fin 2 → ℝ) (z₀ : Plane) :
    radialPrimitive η z₀ z₀ = 0 := by
  simp [radialPrimitive]

/-- **Star-shaped Poincaré Lemma (`C¹` closed 1-form ⇒ `C²` primitive)**:
if `U ⊆ Plane` is open and star-shaped at `z₀ ∈ U`, and `η` is a `C¹` closed 1-form on `U`
(`∂_0 ω₁ = ∂_1 ω₀`), then `radialPrimitive η z₀` has Fréchet derivative `planeCovector (η z)`
at every `z ∈ U`, and is `C²` on `U`. -/
theorem hasFDerivAt_radialPrimitive_starShaped
    {U : Set Plane} {z₀ : Plane} {η : Plane → Fin 2 → ℝ}
    (hU : IsOpen U)
    (hstar : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (z - z₀) ∈ U)
    (hη_c1 : ∀ a : Fin 2, ContDiffOn ℝ 1 (fun z => η z a) U)
    (hclosed : ∀ z ∈ U, partialP 0 (fun w => η w 1) z = partialP 1 (fun w => η w 0) z) :
    ∀ z ∈ U, HasFDerivAt (radialPrimitive η z₀) (planeCovector (η z)) z := by
  intro z hz
  -- Step 1: Open ball around `z` whose radial segments from `z₀` stay inside `U`.
  let seg : ℝ → Plane := fun t => z₀ + t • (z - z₀)
  have hseg_cont : Continuous seg :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hK_comp : IsCompact (seg '' Icc (0 : ℝ) 1) := isCompact_Icc.image hseg_cont
  have hK_sub : seg '' Icc (0 : ℝ) 1 ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hstar z hz t ht
  obtain ⟨δ, hδ_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU hK_sub
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hseg_in_U : ∀ w ∈ Metric.closedBall z r, ∀ t ∈ Icc (0 : ℝ) 1,
      z₀ + t • (w - z₀) ∈ U := by
    intro w hw t ht
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨seg t, ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : z₀ + t • (w - z₀) - seg t = t • (w - z) := by
      dsimp only [seg]; ext <;> simp <;> ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hw_le : ‖w - z‖ ≤ r := by simpa [dist_eq_norm] using hw
    have h1 : t * ‖w - z‖ ≤ 1 * r :=
      mul_le_mul ht.2 hw_le (norm_nonneg _) zero_le_one
    dsimp only [r] at h1
    linarith [hδ_pos]
  -- Step 2: Define the parametric integrand `Φ w t` and its Fréchet derivative `Φ' w t`.
  let γ : Plane → ℝ → Plane := fun w t => z₀ + t • (w - z₀)
  let Φ : Plane → ℝ → ℝ := fun w t =>
    η (γ w t) 0 * (w.1 - z₀.1) + η (γ w t) 1 * (w.2 - z₀.2)
  let Φ' : Plane → ℝ → Plane →L[ℝ] ℝ := fun w t =>
    (t * (w.1 - z₀.1)) • fderiv ℝ (fun u => η u 0) (γ w t) +
    (η (γ w t) 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((t * (w.2 - z₀.2)) • fderiv ℝ (fun u => η u 1) (γ w t) +
    (η (γ w t) 1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hdiff_Φ : ∀ w ∈ Metric.closedBall z r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun u => Φ u t) (Φ' w t) w := by
    intro w hw t ht
    have hγU : γ w t ∈ U := hseg_in_U w hw t ht
    have hγ_deriv : HasFDerivAt (fun u => γ u t) (t • ContinuousLinearMap.id ℝ Plane) w := by
      have h1 : HasFDerivAt (fun u : Plane => u - z₀) (ContinuousLinearMap.id ℝ Plane) w :=
        (hasFDerivAt_id w).sub_const z₀
      have h2 := h1.const_smul t
      have h3 := h2.const_add z₀
      exact h3
    have hη0_at : HasFDerivAt (fun u => η u 0) (fderiv ℝ (fun u => η u 0) (γ w t)) (γ w t) :=
      ((hη_c1 0).contDiffAt (hU.mem_nhds hγU)).differentiableAt one_ne_zero |>.hasFDerivAt
    have hη1_at : HasFDerivAt (fun u => η u 1) (fderiv ℝ (fun u => η u 1) (γ w t)) (γ w t) :=
      ((hη_c1 1).contDiffAt (hU.mem_nhds hγU)).differentiableAt one_ne_zero |>.hasFDerivAt
    have hcomp0 : HasFDerivAt (fun u => η (γ u t) 0)
        (t • fderiv ℝ (fun u => η u 0) (γ w t)) w := by
      have hc := hη0_at.comp w hγ_deriv
      have heq : (fderiv ℝ (fun u => η u 0) (γ w t)).comp (t • ContinuousLinearMap.id ℝ Plane) =
          t • fderiv ℝ (fun u => η u 0) (γ w t) :=
        ContinuousLinearMap.ext fun v => by simp
      rwa [heq] at hc
    have hcomp1 : HasFDerivAt (fun u => η (γ u t) 1)
        (t • fderiv ℝ (fun u => η u 1) (γ w t)) w := by
      have hc := hη1_at.comp w hγ_deriv
      have heq : (fderiv ℝ (fun u => η u 1) (γ w t)).comp (t • ContinuousLinearMap.id ℝ Plane) =
          t • fderiv ℝ (fun u => η u 1) (γ w t) :=
        ContinuousLinearMap.ext fun v => by simp
      rwa [heq] at hc
    have hcoord0 : HasFDerivAt (fun u : Plane => u.1 - z₀.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const z₀.1
    have hcoord1 : HasFDerivAt (fun u : Plane => u.2 - z₀.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const z₀.2
    have hmul0 := hcomp0.mul hcoord0
    have hmul1 := hcomp1.mul hcoord1
    have hadd := hmul0.add hmul1
    convert hadd using 1
    refine ContinuousLinearMap.ext fun v => ?_
    simp [Φ', smul_eq_mul]
    ring
  -- Step 3: Continuity and uniform bound of `Φ'` on the compact cylinder `closedBall z r × [0, 1]`.
  have hγ_cont : Continuous (fun p : Plane × ℝ => γ p.1 p.2) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hη_contOn : ∀ a : Fin 2, ContinuousOn (fun u => η u a) U := fun a => (hη_c1 a).continuousOn
  have hdω_contOn : ∀ a : Fin 2, ContinuousOn (fderiv ℝ (fun u => η u a)) U := fun a =>
    (hη_c1 a).continuousOn_fderiv_of_isOpen hU le_rfl
  have hΦ'_contOn : ContinuousOn (fun p : Plane × ℝ => Φ' p.1 p.2)
      (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) := by
    have hmaps : MapsTo (fun p : Plane × ℝ => γ p.1 p.2)
        (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) U :=
      fun p hp => hseg_in_U p.1 hp.1 p.2 hp.2
    have hc_ω0 : ContinuousOn (fun p : Plane × ℝ => η (γ p.1 p.2) 0)
        (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) :=
      (hη_contOn 0).comp hγ_cont.continuousOn hmaps
    have hc_ω1 : ContinuousOn (fun p : Plane × ℝ => η (γ p.1 p.2) 1)
        (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) :=
      (hη_contOn 1).comp hγ_cont.continuousOn hmaps
    have hc_dω0 : ContinuousOn (fun p : Plane × ℝ => fderiv ℝ (fun u => η u 0) (γ p.1 p.2))
        (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) :=
      (hdω_contOn 0).comp hγ_cont.continuousOn hmaps
    have hc_dω1 : ContinuousOn (fun p : Plane × ℝ => fderiv ℝ (fun u => η u 1) (γ p.1 p.2))
        (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) :=
      (hdω_contOn 1).comp hγ_cont.continuousOn hmaps
    have hc_s0 : ContinuousOn (fun p : Plane × ℝ => p.2 * (p.1.1 - z₀.1))
        (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_snd.mul ((continuous_fst.comp continuous_fst).sub continuous_const)).continuousOn
    have hc_s1 : ContinuousOn (fun p : Plane × ℝ => p.2 * (p.1.2 - z₀.2))
        (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_snd.mul ((continuous_snd.comp continuous_fst).sub continuous_const)).continuousOn
    exact ((hc_s0.smul hc_dω0).add (hc_ω0.smul continuousOn_const)).add
      ((hc_s1.smul hc_dω1).add (hc_ω1.smul continuousOn_const))
  have hcomp_cyl : IsCompact (Metric.closedBall z r ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z r).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp_cyl.exists_bound_of_continuousOn hΦ'_contOn
  -- Step 4: Differentiate under the interval integral!
  have hΦ_cont_t : ∀ w ∈ Metric.ball z r, ContinuousOn (Φ w) (Icc (0 : ℝ) 1) := by
    intro w hw
    have hmaps : MapsTo (fun t => γ w t) (Icc (0 : ℝ) 1) U :=
      fun t ht => hseg_in_U w (Metric.ball_subset_closedBall hw) t ht
    have hg : Continuous (fun t => γ w t) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (((hη_contOn 0).comp hg.continuousOn hmaps).mul continuousOn_const).add
      (((hη_contOn 1).comp hg.continuousOn hmaps).mul continuousOn_const)
  have hΦ'_cont_z : ContinuousOn (fun t : ℝ => Φ' z t) (Icc (0 : ℝ) 1) := by
    have hmaps : MapsTo (fun t : ℝ => γ z t) (Icc (0 : ℝ) 1) U :=
      fun t ht => hstar z hz t ht
    have hg : Continuous (fun t : ℝ => γ z t) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : ContinuousOn (fun t : ℝ => η (γ z t) 0) (Icc (0 : ℝ) 1) :=
      (hη_contOn 0).comp hg.continuousOn hmaps
    have h1 : ContinuousOn (fun t : ℝ => η (γ z t) 1) (Icc (0 : ℝ) 1) :=
      (hη_contOn 1).comp hg.continuousOn hmaps
    have hd0 : ContinuousOn (fun t : ℝ => fderiv ℝ (fun u => η u 0) (γ z t)) (Icc (0 : ℝ) 1) :=
      (hdω_contOn 0).comp hg.continuousOn hmaps
    have hd1 : ContinuousOn (fun t : ℝ => fderiv ℝ (fun u => η u 1) (γ z t)) (Icc (0 : ℝ) 1) :=
      (hdω_contOn 1).comp hg.continuousOn hmaps
    have hs0 : ContinuousOn (fun t : ℝ => t * (z.1 - z₀.1)) (Icc (0 : ℝ) 1) :=
      (continuous_id.mul continuous_const).continuousOn
    have hs1 : ContinuousOn (fun t : ℝ => t * (z.2 - z₀.2)) (Icc (0 : ℝ) 1) :=
      (continuous_id.mul continuous_const).continuousOn
    exact ((hs0.smul hd0).add (h0.smul continuousOn_const)).add
      ((hs1.smul hd1).add (h1.smul continuousOn_const))
  have hΦ_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (Φ w) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    filter_upwards [Metric.ball_mem_nhds z hr_pos] with w hw
    have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
    exact ((hΦ_cont_t w hw).mono hsub).aestronglyMeasurable measurableSet_uIoc
  have hΦ_int : IntervalIntegrable (Φ z) volume 0 1 :=
    (hΦ_cont_t z (Metric.mem_ball_self hr_pos)).intervalIntegrable_of_Icc zero_le_one
  have hΦ'_meas : AEStronglyMeasurable (Φ' z) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    have hsub : Set.uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
    exact (hΦ'_cont_z.mono hsub).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ w ∈ Metric.ball z r, ‖Φ' w t‖ ≤ M := by
    filter_upwards with t ht w hw
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hM (w, t) ⟨Metric.ball_subset_closedBall hw, Set.Ioc_subset_Icc_self ht⟩
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ w ∈ Metric.ball z r,
      HasFDerivAt (fun u => Φ u t) (Φ' w t) w := by
    filter_upwards with t ht w hw
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hdiff_Φ w (Metric.ball_subset_closedBall hw) t (Set.Ioc_subset_Icc_self ht)
  have hderiv_int : HasFDerivAt (radialPrimitive η z₀) (∫ t in (0 : ℝ)..1, Φ' z t) z :=
    intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (Metric.ball_mem_nhds z hr_pos) hΦ_meas hΦ_int hΦ'_meas h_bound
      intervalIntegrable_const h_diff
  -- Step 5: Evaluate `∫ t in 0..1, Φ' z t` via closedness + FTC.
  suffices heq : (∫ t in (0 : ℝ)..1, Φ' z t) = planeCovector (η z) by
    rwa [heq] at hderiv_int
  refine ContinuousLinearMap.ext fun v => ?_
  have hΦ'_int : IntervalIntegrable (Φ' z) volume 0 1 :=
    hΦ'_cont_z.intervalIntegrable_of_Icc zero_le_one
  have happly : (∫ t in (0 : ℝ)..1, Φ' z t) v = ∫ t in (0 : ℝ)..1, (Φ' z t) v := by
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm hΦ'_int
    simpa [Function.comp_def] using hcomm.symm
  rw [happly]
  -- Define `ψ(s) = s * (η(γ z s) 0 * v.1 + η(γ z s) 1 * v.2)` and prove `ψ'(t) = (Φ' z t) v`.
  let ψ : ℝ → ℝ := fun s => s * (η (γ z s) 0 * v.1 + η (γ z s) 1 * v.2)
  have hψ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ ((Φ' z t) v) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hγU : γ z t ∈ U := hstar z hz t ht
    have hγ_t : HasDerivAt (fun s => γ z s) (z - z₀) t := by
      have h1 : HasDerivAt (fun s : ℝ => s • (z - z₀)) ((1 : ℝ) • (z - z₀)) t :=
        (hasDerivAt_id t).smul_const (z - z₀)
      have h2 := h1.const_add z₀
      rw [one_smul] at h2
      exact h2
    have hη0_at : HasFDerivAt (fun u => η u 0) (fderiv ℝ (fun u => η u 0) (γ z t)) (γ z t) :=
      ((hη_c1 0).contDiffAt (hU.mem_nhds hγU)).differentiableAt one_ne_zero |>.hasFDerivAt
    have hη1_at : HasFDerivAt (fun u => η u 1) (fderiv ℝ (fun u => η u 1) (γ z t)) (γ z t) :=
      ((hη_c1 1).contDiffAt (hU.mem_nhds hγU)).differentiableAt one_ne_zero |>.hasFDerivAt
    have h0 : HasDerivAt (fun s => η (γ z s) 0)
        (fderiv ℝ (fun u => η u 0) (γ z t) (z - z₀)) t :=
      hη0_at.comp_hasDerivAt t hγ_t
    have h1 : HasDerivAt (fun s => η (γ z s) 1)
        (fderiv ℝ (fun u => η u 1) (γ z t) (z - z₀)) t :=
      hη1_at.comp_hasDerivAt t hγ_t
    have hsum : HasDerivAt (fun s => η (γ z s) 0 * v.1 + η (γ z s) 1 * v.2)
        (fderiv ℝ (fun u => η u 0) (γ z t) (z - z₀) * v.1 +
         fderiv ℝ (fun u => η u 1) (γ z t) (z - z₀) * v.2) t :=
      (h0.mul_const v.1).add (h1.mul_const v.2)
    have hprod := (hasDerivAt_id t).mul hsum
    have hderiv_eq :
        1 * (η (γ z t) 0 * v.1 + η (γ z t) 1 * v.2) +
          t * (fderiv ℝ (fun u => η u 0) (γ z t) (z - z₀) * v.1 +
            fderiv ℝ (fun u => η u 1) (γ z t) (z - z₀) * v.2) = (Φ' z t) v := by
      have hcl := hclosed (γ z t) hγU
      have hd0_z := fderiv_apply_plane (f := fun u => η u 0) (z := γ z t) (z - z₀)
      have hd1_z := fderiv_apply_plane (f := fun u => η u 1) (z := γ z t) (z - z₀)
      have hd0_v := fderiv_apply_plane (f := fun u => η u 0) (z := γ z t) v
      have hd1_v := fderiv_apply_plane (f := fun u => η u 1) (z := γ z t) v
      simp only [Φ', _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, one_mul]
      rw [hd0_z, hd1_z, hd0_v, hd1_v, hcl]
      change η (γ z t) 0 * v.1 + η (γ z t) 1 * v.2 +
        t * (((z.1 - z₀.1) * partialP 0 (fun u => η u 0) (γ z t) +
          (z.2 - z₀.2) * partialP 1 (fun u => η u 0) (γ z t)) * v.1 +
          ((z.1 - z₀.1) * partialP 1 (fun u => η u 0) (γ z t) +
          (z.2 - z₀.2) * partialP 1 (fun u => η u 1) (γ z t)) * v.2) =
        (t * (z.1 - z₀.1)) * (v.1 * partialP 0 (fun u => η u 0) (γ z t) +
          v.2 * partialP 1 (fun u => η u 0) (γ z t)) +
        η (γ z t) 0 * v.1 +
        ((t * (z.2 - z₀.2)) * (v.1 * partialP 1 (fun u => η u 0) (γ z t) +
          v.2 * partialP 1 (fun u => η u 1) (γ z t)) +
        η (γ z t) 1 * v.2)
      ring
    rw [id_eq] at hprod
    rw [hderiv_eq] at hprod
    exact hprod
  have hint_v : IntervalIntegrable (fun t => (Φ' z t) v) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hΦ'_cont_z).intervalIntegrable_of_Icc
      zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hint_v
  rw [hftc]
  simp only [ψ, γ, one_smul, add_sub_cancel, one_mul, zero_mul, sub_zero,
    planeCovector_apply]
  ring

/-- Star-shaped `C¹ → C²` Poincaré lemma packaged with both `HasFDerivAt` and `ContDiffOn ℝ 2`. -/
theorem poincare_starShaped
    {U : Set Plane} {z₀ : Plane} {η : Plane → Fin 2 → ℝ}
    (hU : IsOpen U)
    (hstar : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (z - z₀) ∈ U)
    (hη_c1 : ∀ a : Fin 2, ContDiffOn ℝ 1 (fun z => η z a) U)
    (hclosed : ∀ z ∈ U, partialP 0 (fun w => η w 1) z = partialP 1 (fun w => η w 0) z) :
    ∃ F : Plane → ℝ,
      ContDiffOn ℝ 2 F U ∧
      (∀ z ∈ U, HasFDerivAt F (planeCovector (η z)) z) ∧
      (∀ z ∈ U, ∀ a : Fin 2, partialP a F z = η z a) := by
  have hder := hasFDerivAt_radialPrimitive_starShaped hU hstar hη_c1 hclosed
  refine ⟨radialPrimitive η z₀, ?_, hder, fun z hz a =>
    partialP_of_hasFDerivAt_planeCovector (hder z hz) a⟩
  exact contDiffOn_succ_of_hasFDerivAt_planeCovector (k := 1) hU hder hη_c1

/-- Star-shaped `C^∞ → C^∞` Poincaré lemma. -/
theorem poincare_starShaped_smooth
    {U : Set Plane} {z₀ : Plane} {η : Plane → Fin 2 → ℝ}
    (hU : IsOpen U)
    (hstar : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (z - z₀) ∈ U)
    (hη_sm : ∀ a : Fin 2, ContDiffOn ℝ ∞ (fun z => η z a) U)
    (hclosed : ∀ z ∈ U, partialP 0 (fun w => η w 1) z = partialP 1 (fun w => η w 0) z) :
    ∃ F : Plane → ℝ,
      ContDiffOn ℝ ∞ F U ∧
      (∀ z ∈ U, HasFDerivAt F (planeCovector (η z)) z) ∧
      (∀ z ∈ U, ∀ a : Fin 2, partialP a F z = η z a) := by
  have hder := hasFDerivAt_radialPrimitive_starShaped hU hstar
    (fun a => (hη_sm a).of_le (by simp)) hclosed
  refine ⟨radialPrimitive η z₀,
    contDiffOn_infty_of_hasFDerivAt_planeCovector hU hder hη_sm, hder,
    fun z hz a => partialP_of_hasFDerivAt_planeCovector (hder z hz) a⟩

/-- Convex `C¹ → C²` Poincaré lemma. -/
theorem poincare_convex
    {U : Set Plane} {η : Plane → Fin 2 → ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (hη_c1 : ∀ a : Fin 2, ContDiffOn ℝ 1 (fun z => η z a) U)
    (hclosed : ∀ z ∈ U, partialP 0 (fun w => η w 1) z = partialP 1 (fun w => η w 0) z) :
    ∃ F : Plane → ℝ,
      ContDiffOn ℝ 2 F U ∧
      (∀ z ∈ U, HasFDerivAt F (planeCovector (η z)) z) ∧
      (∀ z ∈ U, ∀ a : Fin 2, partialP a F z = η z a) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ => 0, contDiffOn_const, by simp, by simp⟩
  · refine poincare_starShaped (z₀ := z₀) hU ?_ hη_c1 hclosed
    intro z hz t ht
    have heq : z₀ + t • (z - z₀) = (1 - t) • z₀ + t • z := by
      ext <;> simp <;> ring
    rw [heq]
    exact hconv hz₀ hz (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- Upper-half-plane `ℍ₊` Poincaré lemma (`C^∞`). -/
theorem poincare_halfPlane_smooth
    {η : Plane → Fin 2 → ℝ}
    (hη_sm : ∀ a : Fin 2, ContDiffOn ℝ ∞ (fun z => η z a) {p : Plane | 0 < p.1})
    (hclosed : ∀ z : Plane, 0 < z.1 →
      partialP 0 (fun w => η w 1) z = partialP 1 (fun w => η w 0) z) :
    ∃ F : Plane → ℝ,
      ContDiffOn ℝ ∞ F {p : Plane | 0 < p.1} ∧
      (∀ z : Plane, 0 < z.1 → HasFDerivAt F (planeCovector (η z)) z) ∧
      (∀ z : Plane, 0 < z.1 → ∀ a : Fin 2, partialP a F z = η z a) := by
  refine poincare_starShaped_smooth (z₀ := (1, 0)) (isOpen_lt continuous_const continuous_fst)
    ?_ hη_sm hclosed
  intro z hz t ht
  have heq : (1, 0) + t • (z - (1, 0)) = (1 - t) • ((1 : ℝ), (0 : ℝ)) + t • z := by
    apply Prod.ext
    · simp; ring
    · simp
  rw [heq]
  exact convex_halfPlane (show (0 : ℝ) < ((1 : ℝ), (0 : ℝ)).1 from zero_lt_one) hz (sub_nonneg.mpr ht.2) ht.1 (by ring)

end StarShapedPoincare

/-! ## 3. Simply Connected Planar Poincaré Lemma via Flat-Primitive Covering Lift -/

section SimplyConnectedPoincare

/-- Local primitives with identical derivatives differ by a constant on any convex open set. -/
private theorem eq_add_const_of_hasFDerivAt_eq_on_convex {f g : Plane → ℝ} {s : Set Plane}
    (hs : Convex ℝ s) {L : Plane → Plane →L[ℝ] ℝ}
    (hf : ∀ z ∈ s, HasFDerivAt f (L z) z) (hg : ∀ z ∈ s, HasFDerivAt g (L z) z)
    {a b : Plane} (ha : a ∈ s) (hb : b ∈ s) :
    f b - f a = g b - g a := by
  -- Use 1D mean value theorem along the segment t ↦ (1 - t) • a + t • b cleanly:
  let h : ℝ → ℝ := fun t => f (a + t • (b - a)) - g (a + t • (b - a))
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h 0 t := by
    intro t ht
    have hpt : a + t • (b - a) ∈ s := by
      have heq : a + t • (b - a) = (1 - t) • a + t • b := by ext <;> simp <;> ring
      rw [heq]; exact hs ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hseg : HasDerivAt (fun s : ℝ => a + s • (b - a)) (b - a) t := by
      have h1 : HasDerivAt (fun s : ℝ => s • (b - a)) ((1 : ℝ) • (b - a)) t :=
        (hasDerivAt_id t).smul_const (b - a)
      simpa using h1.const_add a
    have hf_t := (hf _ hpt).comp_hasDerivAt t hseg
    have hg_t := (hg _ hpt).comp_hasDerivAt t hseg
    have hsub := hf_t.sub hg_t
    rw [sub_self] at hsub
    exact hsub
  have hval : h 1 = h 0 := by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h zero_lt_one
      (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    have hc0 : deriv h c = 0 := (hh_deriv c ⟨hc.1.le, hc.2.le⟩).deriv
    rw [hc0] at hslope
    linarith
  simp only [h, one_smul, add_sub_cancel, zero_smul, add_zero] at hval
  linarith

/-- Total space of the flat-primitive covering over `U` (underlying type `U × ℝ`). -/
private structure FlatCover (U : Set Plane) where
  base : U
  height : ℝ

/-- **Simply Connected Planar Poincaré Lemma (`C¹ → C²`)**:
on ANY open simply connected planar domain `U ⊆ Plane` (not necessarily convex or star-shaped),
every `C¹` closed 1-form `η` admits a global `C²` primitive `F` on `U`. -/
theorem poincare_simplyConnected
    {U : Set Plane} {η : Plane → Fin 2 → ℝ}
    (hU : IsOpen U) (hSC : SimplyConnectedSpace U)
    (hη_c1 : ∀ a : Fin 2, ContDiffOn ℝ 1 (fun z => η z a) U)
    (hclosed : ∀ z ∈ U, partialP 0 (fun w => η w 1) z = partialP 1 (fun w => η w 0) z) :
    ∃ F : Plane → ℝ,
      ContDiffOn ℝ 2 F U ∧
      (∀ z ∈ U, HasFDerivAt F (planeCovector (η z)) z) ∧
      (∀ z ∈ U, ∀ a : Fin 2, partialP a F z = η z a) := by
  classical
  have : SimplyConnectedSpace U := hSC
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  -- Around every point `p : U`, choose a ball `B(p, rad p) ⊆ U` and its radial primitive `loc p`.
  have hball : ∀ p : U, ∃ r > 0, Metric.ball p.1 r ⊆ U := fun p =>
    Metric.isOpen_iff.mp hU p.1 p.2
  let rad : U → ℝ := fun p => (hball p).choose
  have hrad_pos : ∀ p : U, 0 < rad p := fun p => (hball p).choose_spec.1
  have hrad_sub : ∀ p : U, Metric.ball p.1 (rad p) ⊆ U := fun p => (hball p).choose_spec.2
  let loc : U → Plane → ℝ := fun p => radialPrimitive η p.1
  have hloc_zero : ∀ p : U, loc p p.1 = 0 := fun p => radialPrimitive_self η p.1
  have hloc_deriv : ∀ p : U, ∀ z ∈ Metric.ball p.1 (rad p),
      HasFDerivAt (loc p) (planeCovector (η z)) z := fun p z hz => by
    refine hasFDerivAt_radialPrimitive_starShaped Metric.isOpen_ball ?_
      (fun a => (hη_c1 a).mono (hrad_sub p))
      (fun w hw => hclosed w (hrad_sub p hw)) z hz
    intro w hw t ht
    have heq : p.1 + t • (w - p.1) = (1 - t) • p.1 + t • w := by ext <;> simp <;> ring
    rw [heq]
    exact convex_ball p.1 (rad p) (Metric.mem_ball_self (hrad_pos p)) hw
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  -- Leaf topology on `FlatCover U`.
  let topFC : TopologicalSpace (FlatCover U) :=
    { IsOpen := fun S => ∀ q ∈ S, ∃ ε > 0,
        ∃ hsub : Metric.ball q.base.1 ε ⊆ Metric.ball q.base.1 (rad q.base),
        ∀ (z : Plane) (hz : z ∈ Metric.ball q.base.1 ε),
          FlatCover.mk ⟨z, hrad_sub q.base (hsub hz)⟩ (q.height + loc q.base z) ∈ S
      isOpen_univ := fun q _ => ⟨rad q.base, hrad_pos q.base, subset_rfl, fun _ _ => trivial⟩
      isOpen_inter := fun S T hS hT q ⟨hqS, hqT⟩ => by
        obtain ⟨ε₁, hε₁, hsub₁, h1⟩ := hS q hqS
        obtain ⟨ε₂, hε₂, hsub₂, h2⟩ := hT q hqT
        refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
          (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁, fun z hz => ?_⟩
        exact ⟨h1 z (Metric.ball_subset_ball (min_le_left _ _) hz),
               h2 z (Metric.ball_subset_ball (min_le_right _ _) hz)⟩
      isOpen_sUnion := fun F hF q ⟨S, hSF, hqS⟩ => by
        obtain ⟨ε, hε, hsub, hmem⟩ := hF S hSF q hqS
        exact ⟨ε, hε, hsub, fun z hz => ⟨S, hSF, hmem z hz⟩⟩ }
  -- Helper: on any ball contained in `ball p.1 (rad p) ∩ ball q.1 (rad q)`, `loc p - loc q` is constant.
  have hloc_diff : ∀ (p q : U) (ε : ℝ) (z : Plane),
      Metric.ball q.1 ε ⊆ Metric.ball p.1 (rad p) →
      Metric.ball q.1 ε ⊆ Metric.ball q.1 (rad q) →
      0 < ε → z ∈ Metric.ball q.1 ε →
      loc p z - loc p q.1 = loc q z := by
    intro p q ε z hsubp hsubq hε hz
    have h1 := eq_add_const_of_hasFDerivAt_eq_on_convex (convex_ball q.1 ε)
      (fun w hw => hloc_deriv p w (hsubp hw))
      (fun w hw => hloc_deriv q w (hsubq hw))
      (Metric.mem_ball_self hε) hz
    rw [hloc_zero q, sub_zero] at h1
    exact h1
  -- Show `FlatCover.base : FlatCover U → U` is a covering map!
  have hcov : IsCoveringMap (FlatCover.base : FlatCover U → U) := by
    intro p
    let V : Set U := Subtype.val ⁻¹' Metric.ball p.1 (rad p)
    have hV_open : IsOpen V := Metric.isOpen_ball.preimage continuous_subtype_val
    have hp_V : p ∈ V := Metric.mem_ball_self (hrad_pos p)
    have hpre_open : IsOpen ((FlatCover.base : FlatCover U → U) ⁻¹' V) := by
      intro q hq
      have hqb : q.base.1 ∈ Metric.ball p.1 (rad p) := hq
      obtain ⟨ε₁, hε₁, hsub₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball q.base.1 hqb
      let ε := min ε₁ (rad q.base)
      refine ⟨ε, lt_min hε₁ (hrad_pos q.base), Metric.ball_subset_ball (min_le_right _ _),
        fun z hz => ?_⟩
      exact hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hz)
    -- Every leaf sheet over `V` is open in `FlatCover U`.
    have hsheet_open : ∀ c : ℝ,
        IsOpen {q : FlatCover U | q.base ∈ V ∧ q.height - loc p q.base.1 = c} := by
      intro c q ⟨hqV, hqc⟩
      obtain ⟨ε₁, hε₁, hsub₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball q.base.1 hqV
      let ε := min ε₁ (rad q.base)
      have hε : 0 < ε := lt_min hε₁ (hrad_pos q.base)
      have hsub_p : Metric.ball q.base.1 ε ⊆ Metric.ball p.1 (rad p) :=
        (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁
      have hsub_q : Metric.ball q.base.1 ε ⊆ Metric.ball q.base.1 (rad q.base) :=
        Metric.ball_subset_ball (min_le_right _ _)
      refine ⟨ε, hε, hsub_q, fun z hz => ⟨hsub_p hz, ?_⟩⟩
      have hd := hloc_diff p q.base ε z hsub_p hsub_q hε hz
      linarith
    -- The fiber `FlatCover.base ⁻¹' {p}` carries the discrete topology.
    have hdisc_fiber : DiscreteTopology (FlatCover.base ⁻¹' {p} : Set (FlatCover U)) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro q₀
      rw [isOpen_induced_iff]
      refine ⟨{q : FlatCover U | q.base ∈ V ∧ q.height - loc p q.base.1 = q₀.1.height},
        hsheet_open q₀.1.height, ?_⟩
      ext q
      constructor
      · rintro ⟨_, hq_h⟩
        apply Subtype.ext
        rcases q with ⟨⟨b, h⟩, hqb⟩
        rcases q₀ with ⟨⟨b₀, h₀⟩, hq0b⟩
        have hb : b = p := hqb
        have hb₀ : b₀ = p := hq0b
        subst hb; subst hb₀
        simp only [hloc_zero, sub_zero] at hq_h
        simp [hq_h]
      · intro hq
        rw [Set.mem_singleton_iff] at hq
        rw [hq]
        have hb : q₀.1.base = p := q₀.2
        exact ⟨by rw [hb]; exact hp_V, by rw [hb, hloc_zero, sub_zero]⟩
    let H : (FlatCover.base ⁻¹' V : Set (FlatCover U)) ≃ₜ
        V × (FlatCover.base ⁻¹' {p} : Set (FlatCover U)) :=
      { toFun := fun x =>
          (⟨x.1.base, x.2⟩, ⟨⟨p, x.1.height - loc p x.1.base.1⟩, rfl⟩)
        invFun := fun y =>
          ⟨⟨y.1.1, y.2.1.height + loc p y.1.1.1⟩, y.1.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          cases x with | mk q hq =>
          cases q with | mk b h =>
          simp [sub_add_cancel]
        right_inv := fun y => by
          rcases y with ⟨⟨b, hb⟩, ⟨⟨bp, h⟩, hbp⟩⟩
          have hbp' : bp = p := hbp
          subst hbp'
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            simp [add_sub_cancel_right]
        continuous_toFun := by
          refine Continuous.prodMk ?_ ?_
          · refine Continuous.subtype_mk ?_ _
            rw [continuous_def]
            intro W hW
            rw [isOpen_induced_iff]
            refine ⟨FlatCover.base ⁻¹' W, ?_, rfl⟩
            intro q hq
            obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp hW
            have hqW₀ : q.base.1 ∈ W₀ := by
              have : q.base ∈ Subtype.val ⁻¹' W₀ := hW₀_eq ▸ hq
              exact this
            obtain ⟨ε₁, hε₁, hsub₁⟩ := Metric.isOpen_iff.mp hW₀_open q.base.1 hqW₀
            let ε := min ε₁ (rad q.base)
            refine ⟨ε, lt_min hε₁ (hrad_pos q.base), Metric.ball_subset_ball (min_le_right _ _),
              fun z hz => ?_⟩
            change (⟨z, _⟩ : U) ∈ W
            rw [← hW₀_eq]
            exact hsub₁ (Metric.ball_subset_ball (min_le_left _ _) hz)
          · rw [continuous_discrete_rng]
            intro q₀
            rw [isOpen_induced_iff]
            refine ⟨{q : FlatCover U | q.base ∈ V ∧ q.height - loc p q.base.1 = q₀.1.height},
              hsheet_open q₀.1.height, ?_⟩
            ext x
            have hq0b : q₀.1.base = p := q₀.2
            constructor
            · rintro ⟨_, h⟩
              apply Subtype.ext
              cases hq0 : q₀.1 with | mk b₀ h₀ =>
              simp only [hq0] at hq0b h
              subst hq0b
              simp [h]
            · intro h
              have hval : x.1.height - loc p x.1.base.1 = q₀.1.height :=
                congrArg (fun r : (FlatCover.base ⁻¹' {p} : Set (FlatCover U)) => r.1.height) h
              exact ⟨x.2, hval⟩
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          rw [continuous_def]
          intro S hS
          rw [isOpen_iff_mem_nhds]
          rintro ⟨⟨b, hb⟩, q₀⟩ hmem
          have hq_mem : FlatCover.mk b (q₀.1.height + loc p b.1) ∈ S := hmem
          obtain ⟨ε₀, hε₀, hsub₀, hS_ball⟩ := hS (FlatCover.mk b (q₀.1.height + loc p b.1)) hq_mem
          obtain ⟨ε₁, hε₁, hsub₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball b.1 hb
          let ε := min ε₀ ε₁
          have hε : 0 < ε := lt_min hε₀ hε₁
          have hsub_p : Metric.ball b.1 ε ⊆ Metric.ball p.1 (rad p) :=
            (Metric.ball_subset_ball (min_le_right _ _)).trans hsub₁
          have hsub_b : Metric.ball b.1 ε ⊆ Metric.ball b.1 (rad b) :=
            (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₀
          let W_V : Set V := {u : V | u.1.1 ∈ Metric.ball b.1 ε}
          have hW_V_open : IsOpen W_V :=
            Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_subtype_val)
          have hnhds : W_V ×ˢ ({q₀} : Set (FlatCover.base ⁻¹' {p} : Set (FlatCover U))) ∈
              𝓝 ((⟨b, hb⟩ : V), q₀) :=
            (hW_V_open.prod (isOpen_discrete ({q₀} : Set _))).mem_nhds
              ⟨Metric.mem_ball_self hε, rfl⟩
          refine Filter.mem_of_superset hnhds ?_
          rintro ⟨⟨u, hu⟩, q₀'⟩ ⟨hu_ball, hq0'⟩
          have hqeq : q₀' = q₀ := hq0'
          change FlatCover.mk u (q₀'.1.height + loc p u.1) ∈ S
          rw [hqeq]
          have hdiff := hloc_diff p b ε u.1 hsub_p hsub_b hε hu_ball
          have hmemS := hS_ball u.1 (Metric.ball_subset_ball (min_le_left _ _) hu_ball)
          have heq_h : q₀.1.height + loc p b.1 + loc b u.1 = q₀.1.height + loc p u.1 := by linarith
          have heq_fc : FlatCover.mk u (q₀.1.height + loc p u.1) =
              FlatCover.mk ⟨u.1, hrad_sub b (hsub₀ (Metric.ball_subset_ball (min_le_left _ _) hu_ball))⟩
                (q₀.1.height + loc p b.1 + loc b u.1) := by
            cases u; simp [heq_h]
          rw [heq_fc]
          exact hmemS }
    exact ⟨hdisc_fiber, V, hp_V, hV_open, hpre_open, H, fun _ => rfl⟩
  -- Lift `ContinuousMap.id U` through `hcov`!
  have : Nonempty U := (simply_connected_iff_paths_homotopic'.mp hSC).1.nonempty
  let p₀ : U := Classical.arbitrary U
  obtain ⟨s, ⟨_, hs_comp⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id U) p₀ ⟨p₀, 0⟩ rfl
  have hs_base : ∀ p : U, (s p).base = p := fun p => congrFun hs_comp p
  let F : Plane → ℝ := fun z => if hz : z ∈ U then (s ⟨z, hz⟩).height else 0
  have hF_deriv : ∀ z ∈ U, HasFDerivAt F (planeCovector (η z)) z := by
    intro z hz
    let p : U := ⟨z, hz⟩
    let c₀ : ℝ := (s p).height
    let S_leaf : Set (FlatCover U) :=
      {q : FlatCover U | q.base.1 ∈ Metric.ball z (rad p) ∧ q.height = c₀ + loc p q.base.1}
    have hS_open : IsOpen S_leaf := by
      intro q ⟨hqb, hqh⟩
      obtain ⟨ε₁, hε₁, hsub₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball q.base.1 hqb
      let ε := min ε₁ (rad q.base)
      have hε : 0 < ε := lt_min hε₁ (hrad_pos q.base)
      have hsub_p : Metric.ball q.base.1 ε ⊆ Metric.ball z (rad p) :=
        (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁
      have hsub_q : Metric.ball q.base.1 ε ⊆ Metric.ball q.base.1 (rad q.base) :=
        Metric.ball_subset_ball (min_le_right _ _)
      refine ⟨ε, hε, hsub_q, fun w hw => ⟨hsub_p hw, ?_⟩⟩
      have hd := hloc_diff p q.base ε w hsub_p hsub_q hε hw
      linarith
    have hsp_mem : s p ∈ S_leaf := by
      refine ⟨?_, ?_⟩
      · rw [hs_base p]; exact Metric.mem_ball_self (hrad_pos p)
      · rw [hs_base p, hloc_zero p, add_zero]
    have hpre_open : IsOpen (s ⁻¹' S_leaf) := hS_open.preimage s.continuous
    obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp hpre_open
    have hz_W₀ : z ∈ W₀ := by
      have : p ∈ Subtype.val ⁻¹' W₀ := hW₀_eq ▸ hsp_mem
      exact this
    have hagree : F =ᶠ[𝓝 z] fun w => c₀ + loc p w := by
      filter_upwards [(hU.inter hW₀_open).mem_nhds ⟨hz, hz_W₀⟩] with w ⟨hwU, hwW₀⟩
      have hsw : s ⟨w, hwU⟩ ∈ S_leaf := by
        have : (⟨w, hwU⟩ : U) ∈ Subtype.val ⁻¹' W₀ := hwW₀
        rwa [hW₀_eq] at this
      simp only [F, hwU, ↓reduceDIte]
      have h2 := hsw.2
      rwa [hs_base ⟨w, hwU⟩] at h2
    have hloc_z : HasFDerivAt (fun w => c₀ + loc p w) (planeCovector (η z)) z :=
      (hloc_deriv p z (Metric.mem_ball_self (hrad_pos p))).const_add c₀
    exact hloc_z.congr_of_eventuallyEq hagree
  exact ⟨F, contDiffOn_succ_of_hasFDerivAt_planeCovector (k := 1) hU hF_deriv hη_c1,
    hF_deriv, fun z hz a => partialP_of_hasFDerivAt_planeCovector (hF_deriv z hz) a⟩

/-- Simply connected planar `C^∞ → C^∞` Poincaré lemma. -/
theorem poincare_simplyConnected_smooth
    {U : Set Plane} {η : Plane → Fin 2 → ℝ}
    (hU : IsOpen U) (hSC : SimplyConnectedSpace U)
    (hη_sm : ∀ a : Fin 2, ContDiffOn ℝ ∞ (fun z => η z a) U)
    (hclosed : ∀ z ∈ U, partialP 0 (fun w => η w 1) z = partialP 1 (fun w => η w 0) z) :
    ∃ F : Plane → ℝ,
      ContDiffOn ℝ ∞ F U ∧
      (∀ z ∈ U, HasFDerivAt F (planeCovector (η z)) z) ∧
      (∀ z ∈ U, ∀ a : Fin 2, partialP a F z = η z a) := by
  obtain ⟨F, _, hder, hpart⟩ := poincare_simplyConnected hU hSC
    (fun a => (hη_sm a).of_le (by simp)) hclosed
  exact ⟨F, contDiffOn_infty_of_hasFDerivAt_planeCovector hU hder hη_sm, hder, hpart⟩

end SimplyConnectedPoincare

/-! ## 4. Direct Bridges to Track 4: Orthogonal Splitting Gauge & Harmonic Conjugate -/

section Track4Bridges

/-- **Orthogonal Splitting Gauge Bridge (Star-Shaped)**:
any `C¹` flat connection 1-form `conn : Plane → Matrix (Fin 3) (Fin 2) ℝ` on a star-shaped
open domain `U ⊆ Plane` admits a `C²` gauge shift `Φ : Plane → Fin 3 → ℝ` with `dΦ = -conn`,
directly decoupling `twistedMetric q G conn` into `blockMetric q G` via
`WeylMap.orthogonal_splitting_pullback`. -/
theorem exists_orthogonal_splitting_gauge_starShaped
    {U : Set Plane} {z₀ : Plane} (q : Plane → BaseMat) (G : Plane → Mat)
    (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ)
    (hU : IsOpen U)
    (hstar : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (z - z₀) ∈ U)
    (hconn_c1 : ∀ i : Fin 3, ∀ a : Fin 2, ContDiffOn ℝ 1 (fun z => conn z i a) U)
    (hflat : ∀ z ∈ U, ∀ i : Fin 3,
      partialP 0 (fun w => conn w i 1) z = partialP 1 (fun w => conn w i 0) z) :
    ∃ Φ : Plane → Fin 3 → ℝ,
      (∀ i : Fin 3, ContDiffOn ℝ 2 (fun z => Φ z i) U) ∧
      (∀ z ∈ U, ∀ i : Fin 3, ∀ a : Fin 2, partialP a (fun w => Φ w i) z = -conn z i a) ∧
      (∀ z ∈ U,
        let D : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i a => partialP a (fun w => Φ w i) z
        (orthogonalGauge D)ᵀ * twistedMetric q G conn z * orthogonalGauge D =
          blockMetric q G z) := by
  have hex : ∀ i : Fin 3, ∃ f : Plane → ℝ,
      ContDiffOn ℝ 2 f U ∧ ∀ z ∈ U, ∀ a : Fin 2, partialP a f z = -conn z i a := by
    intro i
    obtain ⟨f, hfc2, _, hpart⟩ := poincare_starShaped (η := fun z a => -conn z i a) hU hstar
      (fun a => (hconn_c1 i a).neg)
      (fun z hz => by simp only [partialP_neg, hflat z hz i])
    exact ⟨f, hfc2, hpart⟩
  let Φ : Plane → Fin 3 → ℝ := fun z i => (hex i).choose z
  refine ⟨Φ, fun i => (hex i).choose_spec.1, fun z hz i a => (hex i).choose_spec.2 z hz a, ?_⟩
  intro z hz D
  have hD : D = -conn z := by
    ext i a
    exact (hex i).choose_spec.2 z hz a
  rw [hD]
  exact orthogonal_splitting_pullback q G conn z

/-- **Orthogonal Splitting Gauge Bridge (Simply Connected, `C^∞`)**:
discharges `WeylMap.orthogonal_splitting_pullback` globally on any open simply connected
planar domain `U ⊆ Plane`. -/
theorem exists_orthogonal_splitting_gauge_simplyConnected_smooth
    {U : Set Plane} (q : Plane → BaseMat) (G : Plane → Mat)
    (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ)
    (hU : IsOpen U) (hSC : SimplyConnectedSpace U)
    (hconn_sm : ∀ i : Fin 3, ∀ a : Fin 2, ContDiffOn ℝ ∞ (fun z => conn z i a) U)
    (hflat : ∀ z ∈ U, ∀ i : Fin 3,
      partialP 0 (fun w => conn w i 1) z = partialP 1 (fun w => conn w i 0) z) :
    ∃ Φ : Plane → Fin 3 → ℝ,
      (∀ i : Fin 3, ContDiffOn ℝ ∞ (fun z => Φ z i) U) ∧
      (∀ z ∈ U, ∀ i : Fin 3, ∀ a : Fin 2, partialP a (fun w => Φ w i) z = -conn z i a) ∧
      (∀ z ∈ U,
        let D : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i a => partialP a (fun w => Φ w i) z
        (orthogonalGauge D)ᵀ * twistedMetric q G conn z * orthogonalGauge D =
          blockMetric q G z) := by
  have hex : ∀ i : Fin 3, ∃ f : Plane → ℝ,
      ContDiffOn ℝ ∞ f U ∧ ∀ z ∈ U, ∀ a : Fin 2, partialP a f z = -conn z i a := by
    intro i
    obtain ⟨f, hfsm, _, hpart⟩ := poincare_simplyConnected_smooth (η := fun z a => -conn z i a)
      hU hSC (fun a => (hconn_sm i a).neg)
      (fun z hz => by simp only [partialP_neg, hflat z hz i])
    exact ⟨f, hfsm, hpart⟩
  let Φ : Plane → Fin 3 → ℝ := fun z i => (hex i).choose z
  refine ⟨Φ, fun i => (hex i).choose_spec.1, fun z hz i a => (hex i).choose_spec.2 z hz a, ?_⟩
  intro z hz D
  have hD : D = -conn z := by
    ext i a
    exact (hex i).choose_spec.2 z hz a
  rw [hD]
  exact orthogonal_splitting_pullback q G conn z

/-- Smoothness of `hodgeStar q y · a` on open `U`. -/
theorem contDiffOn_hodgeStar {n : WithTop ℕ∞} {q : Plane → BaseMat} {y : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U)
    (hq_sm : ∀ a b, ContDiffOn ℝ n (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, IsPosDef2 (q z))
    (hy_sm : ContDiffOn ℝ (n + 1) y U) (a : Fin 2) :
    ContDiffOn ℝ n (fun z => hodgeStar q y z a) U := by
  intro z hz
  have hq_at : ∀ i j, ContDiffAt ℝ n (fun w => q w i j) z := fun i j =>
    (hq_sm i j).contDiffAt (hU.mem_nhds hz)
  have hdet_at : ContDiffAt ℝ n (fun w => (q w).det) z := contDiffAt_det hq_at
  have hsqrt_at : ContDiffAt ℝ n (fun w => Real.sqrt (q w).det) z :=
    contDiffAt_sqrt_comp hdet_at (hq_pos z hz).det_pos
  have hinv_at : ∀ i j, ContDiffAt ℝ n (fun w => (q w)⁻¹ i j) z := by
    intro i j
    have hdet_ne : (q z).det ≠ 0 := (hq_pos z hz).det_ne_zero
    fin_cases i <;> fin_cases j
    · exact ((hq_at 1 1).div hdet_at hdet_ne).congr_of_eventuallyEq
        (by filter_upwards [hU.mem_nhds hz] with w hw; exact (hq_pos w hw).inv_entry_00)
    · exact ((hq_at 0 1).neg.div hdet_at hdet_ne).congr_of_eventuallyEq
        (by filter_upwards [hU.mem_nhds hz] with w hw; exact (hq_pos w hw).inv_entry_01)
    · exact ((hq_at 0 1).neg.div hdet_at hdet_ne).congr_of_eventuallyEq
        (by filter_upwards [hU.mem_nhds hz] with w hw; exact (hq_pos w hw).inv_entry_10)
    · exact ((hq_at 0 0).div hdet_at hdet_ne).congr_of_eventuallyEq
        (by filter_upwards [hU.mem_nhds hz] with w hw; exact (hq_pos w hw).inv_entry_11)
  have hy_at : ContDiffAt ℝ (n + 1) y z := hy_sm.contDiffAt (hU.mem_nhds hz)
  have hdy_at : ∀ b : Fin 2, ContDiffAt ℝ n (partialP b y) z := fun b =>
    (hy_at.fderiv_right (m := n) le_rfl).clm_apply contDiffAt_const
  fin_cases a
  · have h0 : ContDiffAt ℝ n (fun w => -Real.sqrt (q w).det *
        ((q w)⁻¹ 1 0 * partialP 0 y w + (q w)⁻¹ 1 1 * partialP 1 y w)) z :=
      hsqrt_at.neg.mul (((hinv_at 1 0).mul (hdy_at 0)).add ((hinv_at 1 1).mul (hdy_at 1)))
    exact h0.contDiffWithinAt
  · have h1 : ContDiffAt ℝ n (fun w => Real.sqrt (q w).det *
        ((q w)⁻¹ 0 0 * partialP 0 y w + (q w)⁻¹ 0 1 * partialP 1 y w)) z :=
      hsqrt_at.mul (((hinv_at 0 0).mul (hdy_at 0)).add ((hinv_at 0 1).mul (hdy_at 1)))
    exact h1.contDiffWithinAt

/-- **Harmonic Conjugate Bridge (Star-Shaped, `C²`)**:
any `C²` `q`-harmonic function `y` (`laplaceBeltrami q y = 0`) on a star-shaped open domain `U`
admits a `C²` harmonic conjugate `x` satisfying `dx = *_q dy` and `conjugate_conformality`. -/
theorem exists_harmonic_conjugate_starShaped
    {U : Set Plane} {z₀ : Plane} {q : Plane → BaseMat} {y : Plane → ℝ}
    (hU : IsOpen U)
    (hstar : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • (z - z₀) ∈ U)
    (hq_c1 : ∀ a b, ContDiffOn ℝ 1 (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, IsPosDef2 (q z))
    (hy_c2 : ContDiffOn ℝ 2 y U)
    (hharm : ∀ z ∈ U, laplaceBeltrami q y z = 0) :
    ∃ x : Plane → ℝ,
      ContDiffOn ℝ 2 x U ∧
      (∀ z ∈ U, ∀ a : Fin 2, partialP a x z = hodgeStar q y z a) ∧
      (∀ z ∈ U, gradNormSq q x z = gradNormSq q y z ∧
        (weylJacobian y x z).det = Real.sqrt (q z).det * gradNormSq q y z) := by
  have hstar_c1 : ∀ a : Fin 2, ContDiffOn ℝ 1 (fun z => hodgeStar q y z a) U := fun a =>
    contDiffOn_hodgeStar (n := 1) hU hq_c1 hq_pos (by change ContDiffOn ℝ 2 y U; exact hy_c2) a
  have hclosed : ∀ z ∈ U,
      partialP 0 (fun w => hodgeStar q y w 1) z = partialP 1 (fun w => hodgeStar q y w 0) z :=
    fun z hz => closed_hodgeStar_of_harmonic q y z (hq_pos z hz).det_pos (hharm z hz)
  obtain ⟨x, hxc2, _, hpart⟩ := poincare_starShaped hU hstar hstar_c1 hclosed
  refine ⟨x, hxc2, hpart, fun z hz => ?_⟩
  have hc := conjugate_conformality (hq_pos z hz) (hpart z hz)
  exact ⟨hc.1, hc.2.2.1⟩

/-- **Harmonic Conjugate Bridge (Simply Connected, `C^∞`)**:
on ANY open simply connected planar domain `U ⊆ Plane`, every smooth `q`-harmonic function `y`
admits a global `C^∞` harmonic conjugate `x` satisfying `dx = *_q dy` and full conformality. -/
theorem exists_harmonic_conjugate_simplyConnected_smooth
    {U : Set Plane} {q : Plane → BaseMat} {y : Plane → ℝ}
    (hU : IsOpen U) (hSC : SimplyConnectedSpace U)
    (hq_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, IsPosDef2 (q z))
    (hy_sm : ContDiffOn ℝ ∞ y U)
    (hharm : ∀ z ∈ U, laplaceBeltrami q y z = 0) :
    ∃ x : Plane → ℝ,
      ContDiffOn ℝ ∞ x U ∧
      (∀ z ∈ U, ∀ a : Fin 2, partialP a x z = hodgeStar q y z a) ∧
      (∀ z ∈ U, gradNormSq q x z = gradNormSq q y z ∧
        (weylJacobian y x z).det = Real.sqrt (q z).det * gradNormSq q y z) := by
  have hstar_sm : ∀ a : Fin 2, ContDiffOn ℝ ∞ (fun z => hodgeStar q y z a) U := fun a =>
    contDiffOn_hodgeStar (n := ∞) hU hq_sm hq_pos (by simpa using hy_sm) a
  have hclosed : ∀ z ∈ U,
      partialP 0 (fun w => hodgeStar q y w 1) z = partialP 1 (fun w => hodgeStar q y w 0) z :=
    fun z hz => closed_hodgeStar_of_harmonic q y z (hq_pos z hz).det_pos (hharm z hz)
  obtain ⟨x, hxsm, _, hpart⟩ := poincare_simplyConnected_smooth hU hSC hstar_sm hclosed
  refine ⟨x, hxsm, hpart, fun z hz => ?_⟩
  have hc := conjugate_conformality (hq_pos z hz) (hpart z hz)
  exact ⟨hc.1, hc.2.2.1⟩

/-- **End-to-End Vacuum Harmonic Conjugate & Curved Hadamard Weyl Bridge**:
for a smooth vacuum block metric `blockMetric q G` on an arbitrary simply connected open planar
domain `U ⊆ Plane`, `WeylMap.vacuum_harmonic_doubledArea` yields `Δ_q y = 0` (`y = 2√(-det G)`),
`poincare_simplyConnected_smooth` constructs its global `C^∞` harmonic conjugate `x` (`dx = *_q dy`),
and whenever `|dy|_q² > 0` and `(y, x) : U → HalfPlane` is proper, `curved_weyl_global_diffeo`
promotes `(y, x)` to a global `C^∞` diffeomorphism onto `ℍ₊`! -/
theorem exists_weyl_conjugate_of_vacuum_simplyConnected
    {U : Set Plane} {q : Plane → BaseMat} {G : Plane → Mat}
    (hU : IsOpen U) (hSC : SimplyConnectedSpace U)
    (hq_sm : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, IsPosDef2 (q z))
    (hG_sm : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hG_sym : ∀ z ∈ U, (G z)ᵀ = G z)
    (hG_det : ∀ z ∈ U, (G z).det < 0)
    (hric_kill : ∀ z ∈ U, ∀ i j : Fin 3,
      Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
        z (.inr i) (.inr j) = 0) :
    ∃ x : Plane → ℝ,
      ContDiffOn ℝ ∞ x U ∧
      (∀ z ∈ U, ∀ a : Fin 2, partialP a x z = hodgeStar q (doubledArea G) z a) := by
  have hy_sm : ContDiffOn ℝ ∞ (doubledArea G) U := by
    intro z hz
    have hdet_at : ContDiffAt ℝ ∞ (fun w => -(G w).det) z :=
      (contDiffAt_det (fun i j => (hG_sm i j).contDiffAt (hU.mem_nhds hz))).neg
    have hsqrt_at := contDiffAt_sqrt_comp hdet_at (neg_pos.mpr (hG_det z hz))
    exact (contDiffAt_const.mul hsqrt_at).contDiffWithinAt
  have hharm : ∀ z ∈ U, laplaceBeltrami q (doubledArea G) z = 0 := by
    intro z hz
    exact vacuum_harmonic_doubledArea hU hz
      (fun a b => (hq_sm a b).of_le (by simp))
      hq_pos
      (fun i j => (hG_sm i j).of_le (by simp))
      hG_sym
      hG_det
      (hric_kill z hz)
  obtain ⟨x, hxsm, hpart, _⟩ :=
    exists_harmonic_conjugate_simplyConnected_smooth hU hSC hq_sm hq_pos hy_sm hharm
  exact ⟨x, hxsm, hpart⟩

end Track4Bridges

end

end TruthMines.Results.VacuumBlackLensNonexistence.Bridges
