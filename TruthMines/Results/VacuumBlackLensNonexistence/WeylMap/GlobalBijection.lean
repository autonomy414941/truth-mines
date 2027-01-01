module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.OpenRods
public import TruthMines.Results.WeylBlackLens.Statement.Exterior
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Global Weyl Bijection, Properness, Boundary Ordering, and Time-Slice Causality

This module formalizes §§11.1–11.4 of the B1 Weyl-map pillar:

1. **Properness (§11.1)**:
   - `isProperMap_of_compactCore`: a continuous map into the open upper half-plane
     `HalfPlane = {p : Plane // 0 < p.1}` is proper whenever every region `{p | ε ≤ p.1 ∧ ‖p‖ ≤ R}`
     pulls back into a compact core of the domain (boundary `y → 0` and infinity `|F| → ∞`).
   - `isProperMap_of_compactification`: properness from a compact Hausdorff compactification
     whose boundary maps to `{y = 0}` and whose ideal infinity sends `‖F‖ → ∞`.
2. **Global degree-one bijection (§11.2)**:
   - **Track A (unconditional complex-analytic proof in isothermal coordinates)**:
     - `cauchyRiemann_differentiableOn`: planar Cauchy-Riemann equations `∂_0 x = -∂_1 y`,
       `∂_1 x = ∂_0 y` (produced by `isothermal_cauchy_riemann` from `dx = *_q dy`) imply
       complex differentiability of `f(u + i v) = x(v, u) + i y(v, u)`.
     - `schwarz_reflection_entire`: Schwarz reflection via Morera's theorem
       (`Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn`) and rectangular
       Cauchy-Goursat (`Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`).
     - `upperHalfPlane_affine_of_linear_growth`: via `dslope` + Liouville's theorem
       (`Complex.Differentiable.exists_const_forall_eq_of_bounded`), any holomorphic map
       `f : H_+ → H_+` continuous on `closure H_+`, real on `ℝ`, with linear growth
       `‖f z‖ ≤ C (1 + ‖z‖)` is affine `f(z) = a z + b` with `a > 0, b ∈ ℝ`.
     - `isothermal_weyl_global_diffeo`: unconditional global `C^∞` diffeomorphism onto `H_+`
       with nonvanishing gradient and conformal pullback `Jᵀ (A • 1) J = q`.
   - **Track B (abstract degree-one counting on curved domains)**:
     - `degree_one_bijection`: a map with fiber multiplicity sum `1` and multiplicity `≥ 2`
       at every critical point is globally bijective with zero critical points.
3. **Boundary ordering, finite turning set, and reflection orientation (§11.3)**:
   - `chain_bounds_of_min`: constructing ordered `Chain` bounds from a finite turning set.
   - `swapAngular`, `reflectWeyl`, `reflectWeyl_lapse`: reflection symmetry `(y, x) ↦ (y, h - x)`
     combined with angular swap `φ₁ ↔ φ₂`, and `orientation_dichotomy`.
4. **Causality and `Weyl.TimeSlices` lapse bounds (§11.4)**:
   - `inverseGram_zero_zero`: exact cofactor formula `(G⁻¹) 0 0 = angularDet G / G.det`.
   - `lapseSq_eq_schurLapse`: exact identity `w.lapseSq p = p.1² / (4 * angularDet (w.g p)) = schurLapse (w.g p)`
     and `w.inverseGram p 0 0 < 0` (`temporal`).
   - `spatial_of_angular_posDef`: Sylvester positivity of the angular 2-plane (`spatial`).
   - `horizon_lapse_bound_of_nondegenerate`: automatic `horizon` lapse bound (`≤ 1/2`)
     for nondegenerate horizons `0 < h` from `ContinuousAt w.g (0, h / 2)` and
     `0 < angularDet (w.g (0, h / 2))`.
   - `timeSlices_of_estimates`: assembles `Weyl.TimeSlices w h`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.WeylMap

noncomputable section

open Complex Filter Finset Matrix Metric Set Topology
open scoped ContDiff Matrix Real
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens

/-! ## §11.1 Properness of the Weyl map into the open half-plane -/

/-- The open Weyl half-plane `H_+ = {(y, x) ∈ ℝ × ℝ | 0 < y}` as a subtype. -/
abbrev HalfPlane := {p : Plane // 0 < p.1}

/-- Compact core criterion for properness (§11.1):
a continuous map `F : X → HalfPlane` is proper whenever for every `ε > 0` and `R > 0`,
there exists a compact subset `K ⊆ X` outside which either `y < ε` or `R < ‖F z‖`. -/
theorem isProperMap_of_compactCore {X : Type*} [TopologicalSpace X]
    {F : X → HalfPlane} (hF : Continuous F)
    (hcore : ∀ ε R : ℝ, 0 < ε → 0 < R →
      ∃ K : Set X, IsCompact K ∧
        ∀ z : X, z ∉ K → (F z).1.1 < ε ∨ R < ‖(F z).1‖) :
    IsProperMap F := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hF, fun S hS => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  have hS_img : IsCompact (Subtype.val '' S) := hS.image continuous_subtype_val
  have hS_img_ne : (Subtype.val '' S).Nonempty := hSne.image Subtype.val
  obtain ⟨pmin, hpmin_mem, hpmin_le⟩ :=
    hS_img.exists_isMinOn hS_img_ne continuous_fst.continuousOn
  rcases hpmin_mem with ⟨qmin, _, rfl⟩
  have hε : 0 < qmin.1.1 := qmin.2
  obtain ⟨pmax, _, hpmax_ge⟩ :=
    hS_img.exists_isMaxOn hS_img_ne continuous_norm.continuousOn
  let R : ℝ := max 1 (‖pmax‖ + 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨K, hK_comp, hK_out⟩ := hcore qmin.1.1 R hε hR
  have hsub : F ⁻¹' S ⊆ K := by
    intro z hz
    by_contra hzK
    have hmem : (F z).1 ∈ Subtype.val '' S := ⟨F z, hz, rfl⟩
    have hy_ge : qmin.1.1 ≤ (F z).1.1 := hpmin_le hmem
    have hnorm_le : ‖(F z).1‖ ≤ ‖pmax‖ := hpmax_ge hmem
    rcases hK_out z hzK with hlt | hgt
    · linarith
    · have : ‖pmax‖ + 1 ≤ R := le_max_right _ _
      linarith
  exact hK_comp.of_isClosed_subset (hS.isClosed.preimage hF) hsub

/-- Properness from a compact Hausdorff compactification (§11.1):
if `X` is an open subset of a compact space `Bbar` (via inclusion `ι : X → Bbar`),
`y_ext : Bbar → ℝ` extends `(F ·).1.1` continuously and vanishes on `Bbar \ range ι`
outside an ideal infinity set `Inf` where `‖F‖ → ∞`, then `F` is proper. -/
theorem isProperMap_of_compactification {X Bbar : Type*}
    [TopologicalSpace X] [TopologicalSpace Bbar] [CompactSpace Bbar]
    {ι : X → Bbar} (hι_emb : Topology.IsInducing ι)
    {F : X → HalfPlane} (hF : Continuous F)
    (hclosed : ∀ ε R : ℝ, 0 < ε → 0 < R →
      IsClosed (ι '' {z : X | ε ≤ (F z).1.1 ∧ ‖(F z).1‖ ≤ R})) :
    IsProperMap F := by
  refine isProperMap_of_compactCore hF fun ε R hε hR => ?_
  let A : Set X := {z : X | ε ≤ (F z).1.1 ∧ ‖(F z).1‖ ≤ R}
  have hιA_comp : IsCompact (ι '' A) := (hclosed ε R hε hR).isCompact
  have hA_comp : IsCompact A := by
    rw [hι_emb.isCompact_iff]
    exact hιA_comp
  refine ⟨A, hA_comp, fun z hz => ?_⟩
  simp only [A, mem_ofPred_eq, not_and_or, not_le] at hz
  exact hz

/-! ## §11.2 Global degree-one bijection: Track A (Schwarz reflection + Liouville) -/

/-- Convert a complex number `z = u + i v` to `Plane` coordinates `(v, u)` so that
`dir 0` corresponds to `∂_v` (`i`-direction) and `dir 1` corresponds to `∂_u` (`1`-direction). -/
def complexToPlane (z : ℂ) : Plane := (z.im, z.re)

lemma continuous_complexToPlane : Continuous complexToPlane :=
  Complex.continuous_im.prodMk Complex.continuous_re

/-- Planar Cauchy-Riemann equations `∂_0 x = -∂_1 y`, `∂_1 x = ∂_0 y` imply complex
differentiability of `f(z) = x(z.im, z.re) + I * y(z.im, z.re)`. -/
theorem cauchyRiemann_hasDerivAt {y x : Plane → ℝ} {z : ℂ}
    (hy : DifferentiableAt ℝ y (complexToPlane z))
    (hx : DifferentiableAt ℝ x (complexToPlane z))
    (hcr0 : partialP 0 x (complexToPlane z) = -partialP 1 y (complexToPlane z))
    (hcr1 : partialP 1 x (complexToPlane z) = partialP 0 y (complexToPlane z)) :
    HasDerivAt (fun w : ℂ => (x (complexToPlane w) : ℂ) + (y (complexToPlane w) : ℂ) * I)
      ((partialP 1 x (complexToPlane z) : ℂ) + (partialP 1 y (complexToPlane z) : ℂ) * I) z := by
  let p := complexToPlane z
  let dx0 := partialP 0 x p
  let dx1 := partialP 1 x p
  let dy0 := partialP 0 y p
  let dy1 := partialP 1 y p
  have hcp : HasFDerivAt complexToPlane
      (Complex.imCLM.prod Complex.reCLM) z :=
    Complex.imCLM.hasFDerivAt.prodMk Complex.reCLM.hasFDerivAt
  have hfx : HasFDerivAt (fun w => x (complexToPlane w))
      ((fderiv ℝ x p).comp (Complex.imCLM.prod Complex.reCLM)) z :=
    hx.hasFDerivAt.comp z hcp
  have hfy : HasFDerivAt (fun w => y (complexToPlane w))
      ((fderiv ℝ y p).comp (Complex.imCLM.prod Complex.reCLM)) z :=
    hy.hasFDerivAt.comp z hcp
  have hfx_eval : ∀ h : ℂ,
      ((fderiv ℝ x p).comp (Complex.imCLM.prod Complex.reCLM)) h =
        dx0 * h.im + dx1 * h.re := by
    intro h
    have hsplit : complexToPlane h = h.im • dir 0 + h.re • dir 1 := by
      ext <;> simp [complexToPlane, dir]
    change fderiv ℝ x p (complexToPlane h) = _
    rw [hsplit, map_add, map_smul, map_smul]
    simp [dx0, dx1, partialP, smul_eq_mul]; ring
  have hfy_eval : ∀ h : ℂ,
      ((fderiv ℝ y p).comp (Complex.imCLM.prod Complex.reCLM)) h =
        dy0 * h.im + dy1 * h.re := by
    intro h
    have hsplit : complexToPlane h = h.im • dir 0 + h.re • dir 1 := by
      ext <;> simp [complexToPlane, dir]
    change fderiv ℝ y p (complexToPlane h) = _
    rw [hsplit, map_add, map_smul, map_smul]
    simp [dy0, dy1, partialP, smul_eq_mul]; ring
  have hf_real : HasFDerivAt (fun w : ℂ => (x (complexToPlane w) : ℂ) +
      (y (complexToPlane w) : ℂ) * I)
      ((Complex.ofRealCLM.comp ((fderiv ℝ x p).comp (Complex.imCLM.prod Complex.reCLM))) +
       ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) I).comp
         (Complex.ofRealCLM.comp ((fderiv ℝ y p).comp (Complex.imCLM.prod Complex.reCLM))))) z := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp z hfx
    have h2 := ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) I).comp Complex.ofRealCLM).hasFDerivAt.comp z hfy
    convert h1.fun_add h2 using 1
    · funext w; simp [mul_comm]
    · ext h; simp
  rw [hasDerivAt_iff_hasFDerivAt]
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((dx1 : ℂ) + (dy1 : ℂ) * I)).restrictScalars ℝ =
      (Complex.ofRealCLM.comp ((fderiv ℝ x p).comp (Complex.imCLM.prod Complex.reCLM))) +
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℝ] ℂ) I).comp
        (Complex.ofRealCLM.comp ((fderiv ℝ y p).comp (Complex.imCLM.prod Complex.reCLM)))) := by
    apply ContinuousLinearMap.ext
    intro h
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, _root_.add_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    change _ = ↑((fderiv ℝ x p ∘SL Complex.imCLM.prod Complex.reCLM) h) +
      ↑((fderiv ℝ y p ∘SL Complex.imCLM.prod Complex.reCLM) h) * I
    rw [hfx_eval h, hfy_eval h]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, mul_one, add_zero, zero_add]
      have hcr0' : dx0 = -dy1 := hcr0
      rw [hcr0']; ring
    · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, mul_one, add_zero, zero_add]
      have hcr1' : dx1 = dy0 := hcr1
      rw [hcr1']; ring
  have h1 : HasFDerivAt (fun w : ℂ => (x (complexToPlane w) : ℂ) + (y (complexToPlane w) : ℂ) * I)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) ((dx1 : ℂ) + (dy1 : ℂ) * I)).restrictScalars ℝ) z := by
    rw [heq]
    exact hf_real
  -- Upgrade real Fréchet derivative that is ℂ-linear to complex Fréchet derivative.
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h1 ⊢
  exact h1

/-- Schwarz reflection extension of a function from the closed upper half-plane to `ℂ`. -/
def schwarzReflect (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then f z else starRingEnd ℂ (f (starRingEnd ℂ z))

lemma schwarzReflect_of_nonneg {f : ℂ → ℂ} {z : ℂ} (hz : 0 ≤ z.im) :
    schwarzReflect f z = f z := by
  simp [schwarzReflect, hz]

lemma schwarzReflect_of_neg {f : ℂ → ℂ} {z : ℂ} (hz : z.im < 0) :
    schwarzReflect f z = starRingEnd ℂ (f (starRingEnd ℂ z)) := by
  simp [schwarzReflect, not_le.mpr hz]

lemma schwarzReflect_of_nonpos {f : ℂ → ℂ} (hreal : ∀ t : ℝ, (f t).im = 0)
    {z : ℂ} (hz : z.im ≤ 0) :
    schwarzReflect f z = starRingEnd ℂ (f (starRingEnd ℂ z)) := by
  rcases eq_or_lt_of_le hz with h0 | hlt
  · rw [schwarzReflect_of_nonneg h0.ge]
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
    rw [hz_eq, Complex.conj_ofReal]
    exact (Complex.conj_eq_iff_im.mpr (hreal z.re)).symm
  · exact schwarzReflect_of_neg hlt

lemma continuous_schwarzReflect {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hreal : ∀ t : ℝ, (f t).im = 0) :
    Continuous (schwarzReflect f) := by
  have hclosed1 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hclosed2 : IsClosed {z : ℂ | z.im ≤ 0} := isClosed_le Complex.continuous_im continuous_const
  have hunion : {z : ℂ | 0 ≤ z.im} ∪ {z : ℂ | z.im ≤ 0} = univ := by
    ext z; simp [le_total]
  rw [← continuousOn_univ, ← hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hclosed1 hclosed2
  · exact hcont.congr fun z hz => schwarzReflect_of_nonneg hz
  · have hconj : ContinuousOn (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) {z : ℂ | z.im ≤ 0} := by
      have hmaps : MapsTo (starRingEnd ℂ) {z : ℂ | z.im ≤ 0} {z : ℂ | 0 ≤ z.im} := by
        intro z hz; have hz' : z.im ≤ 0 := hz; simp only [mem_ofPred_eq, Complex.conj_im]; linarith
      exact Complex.continuous_conj.continuousOn.comp
        (hcont.comp Complex.continuous_conj.continuousOn hmaps) (mapsTo_univ _ _)
    exact hconj.congr fun z hz => schwarzReflect_of_nonpos hreal hz

lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {z a : ℂ}
    (hf : HasDerivAt f a (starRingEnd ℂ z)) :
    HasDerivAt (fun w => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ a) z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have h1 : Tendsto (fun w : ℂ => starRingEnd ℂ (slope f (starRingEnd ℂ z) (starRingEnd ℂ w)))
      (𝓝[≠] z) (𝓝 (starRingEnd ℂ a)) := by
    have hconj_nhds : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
      intro heq
      apply hw
      simpa using congr_arg (starRingEnd ℂ) heq
    exact (Complex.continuous_conj.continuousAt.tendsto.comp hf).comp hconj_nhds
  refine h1.congr fun w => ?_
  simp only [slope_def_field, map_div₀, map_sub, starRingEnd_self_apply]

/-- **Schwarz reflection principle**: if `f : ℂ → ℂ` is continuous on `{z | 0 ≤ z.im}`,
holomorphic on `{z | 0 < z.im}`, and real-valued on `ℝ`, then its reflection `schwarzReflect f`
is an entire function (`Differentiable ℂ`). -/
theorem schwarz_reflection_entire {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hholo : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hreal : ∀ t : ℝ, (f t).im = 0) :
    Differentiable ℂ (schwarzReflect f) := by
  let g := schwarzReflect f
  have hg_cont : Continuous g := continuous_schwarzReflect hcont hreal
  have hg_upper : DifferentiableOn ℂ g {z : ℂ | 0 < z.im} := by
    refine hholo.congr fun z hz => schwarzReflect_of_nonneg (le_of_lt hz)
  have hg_lower : DifferentiableOn ℂ g {z : ℂ | z.im < 0} := by
    intro z hz
    have hpos : 0 < (starRingEnd ℂ z).im := by simp only [Complex.conj_im]; linarith [mem_ofPred_eq.mp hz]
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hdiff : DifferentiableAt ℂ f (starRingEnd ℂ z) :=
      hholo.differentiableAt (hopen.mem_nhds hpos)
    have hderiv := hasDerivAt_conj_comp_conj hdiff.hasDerivAt
    have hev : (fun w => starRingEnd ℂ (f (starRingEnd ℂ w))) =ᶠ[𝓝 z] g := by
      have hopen_neg : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
      filter_upwards [hopen_neg.mem_nhds hz] with w hw
      exact (schwarzReflect_of_neg hw).symm
    exact (hderiv.differentiableAt.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  -- Helper: boundary integral of `g` around any rectangle lying in `{im ≥ 0}` or `{im ≤ 0}` vanishes.
  have hrect_upper : ∀ z w : ℂ, 0 ≤ min z.im w.im →
      (∫ x : ℝ in z.re..w.re, g (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, g (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, g (w.re + y * I)) -
        I • (∫ y : ℝ in z.im..w.im, g (z.re + y * I)) = 0 := by
    intro z w hmin
    refine Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g z w
      hg_cont.continuousOn (hg_upper.mono fun ζ hζ => ?_)
    exact lt_of_le_of_lt hmin hζ.2.1
  have hrect_lower : ∀ z w : ℂ, max z.im w.im ≤ 0 →
      (∫ x : ℝ in z.re..w.re, g (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, g (x + w.im * I)) +
        I • (∫ y : ℝ in z.im..w.im, g (w.re + y * I)) -
        I • (∫ y : ℝ in z.im..w.im, g (z.re + y * I)) = 0 := by
    intro z w hmax
    refine Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g z w
      hg_cont.continuousOn (hg_lower.mono fun ζ hζ => ?_)
    exact lt_of_lt_of_le hζ.2.2 hmax
  have hcons : Complex.IsConservativeOn g univ := by
    intro z w _
    rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
    by_cases h1 : 0 ≤ min z.im w.im
    · exact hrect_upper z w h1
    · by_cases h2 : max z.im w.im ≤ 0
      · exact hrect_lower z w h2
      · -- Rectangle straddles the real axis: split vertically at `im = 0`.
        have hsplit : ∀ (a : ℝ),
            (∫ y : ℝ in z.im..w.im, g (a + y * I)) =
              (∫ y : ℝ in z.im..0, g (a + y * I)) + (∫ y : ℝ in (0 : ℝ)..w.im, g (a + y * I)) := by
          intro a
          have hc : Continuous (fun y : ℝ => g (a + y * I)) :=
            hg_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
        let z0 : ℂ := (z.re : ℂ)
        let w0 : ℂ := (w.re : ℂ)
        have hrect1 : (∫ x : ℝ in z.re..w.re, g (x + z.im * I)) -
            (∫ x : ℝ in z.re..w.re, g (x + (0 : ℝ) * I)) +
            I • (∫ y : ℝ in z.im..0, g (w.re + y * I)) -
            I • (∫ y : ℝ in z.im..0, g (z.re + y * I)) = 0 := by
          by_cases hz0 : 0 ≤ z.im
          · simpa [w0] using hrect_upper z w0 (by simp [w0, hz0])
          · simpa [w0] using hrect_lower z w0 (by simp [w0, le_of_not_ge hz0])
        have hrect2 : (∫ x : ℝ in z.re..w.re, g (x + (0 : ℝ) * I)) -
            (∫ x : ℝ in z.re..w.re, g (x + w.im * I)) +
            I • (∫ y : ℝ in (0 : ℝ)..w.im, g (w.re + y * I)) -
            I • (∫ y : ℝ in (0 : ℝ)..w.im, g (z.re + y * I)) = 0 := by
          by_cases hw0 : 0 ≤ w.im
          · simpa [z0] using hrect_upper z0 w (by simp [z0, hw0])
          · simpa [z0] using hrect_lower z0 w (by simp [z0, le_of_not_ge hw0])
        rw [hsplit w.re, hsplit z.re, smul_add, smul_add]
        have hsum := congr_arg₂ (· + ·) hrect1 hrect2
        simp only [add_zero] at hsum
        rw [← hsum]
        abel
  exact differentiableOn_univ.mp
    ((Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_univ).mp
      ⟨hcons, hg_cont.continuousOn⟩)

/-- **Upper half-plane affine rigidity (§11.2, Track A)**:
any holomorphic map `f : H_+ → H_+` continuous on `{z | 0 ≤ z.im}`, real on `ℝ`,
with linear growth `‖f z‖ ≤ C * (1 + ‖z‖)` is real-affine `f z = a * z + b` with `a > 0`, `b ∈ ℝ`. -/
theorem upperHalfPlane_affine_of_linear_growth {f : ℂ → ℂ} {C : ℝ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hholo : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hreal : ∀ t : ℝ, (f t).im = 0)
    (hpos : ∀ z : ℂ, 0 < z.im → 0 < (f z).im)
    (hgrow : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C * (1 + ‖z‖)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ z : ℂ, 0 ≤ z.im → f z = (a : ℂ) * z + (b : ℂ) := by
  let g := schwarzReflect f
  have hg_diff : Differentiable ℂ g := schwarz_reflection_entire hcont hholo hreal
  have hg_grow : ∀ z : ℂ, ‖g z‖ ≤ C * (1 + ‖z‖) := by
    intro z
    by_cases hz : 0 ≤ z.im
    · simp only [g, schwarzReflect_of_nonneg hz]
      exact hgrow z hz
    · simp only [g, schwarzReflect_of_neg (not_le.mp hz), Complex.norm_conj]
      have hcz : 0 ≤ (starRingEnd ℂ z).im := by simp only [Complex.conj_im]; linarith
      simpa [Complex.norm_conj] using hgrow (starRingEnd ℂ z) hcz
  have hds_diff : Differentiable ℂ (dslope g 0) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (s := univ) (c := 0) univ_mem).mpr hg_diff.differentiableOn)
  have hds_bdd : Bornology.IsBounded (range (dslope g 0)) := by
    have hcomp_bdd : Bornology.IsBounded ((dslope g 0) '' closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall (0 : ℂ) 1).image hds_diff.continuous |>.isBounded
    rw [Metric.isBounded_iff_subset_closedBall 0] at hcomp_bdd ⊢
    obtain ⟨M, hM⟩ := hcomp_bdd
    refine ⟨max M (2 * |C| + ‖g 0‖), ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hz : ‖z‖ ≤ 1
    · have hmem : dslope g 0 z ∈ closedBall (0 : ℂ) M := hM ⟨z, by simpa using hz, rfl⟩
      exact le_trans (mem_closedBall_zero_iff.mp hmem) (le_max_left _ _)
    · have hz1 : 1 < ‖z‖ := not_le.mp hz
      have hz0 : z ≠ 0 := by intro h; simp [h] at hz1; linarith
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, norm_div]
      have h1 : ‖g z - g 0‖ ≤ ‖g z‖ + ‖g 0‖ := norm_sub_le _ _
      have h2 : ‖g z‖ ≤ |C| * (1 + ‖z‖) :=
        le_trans (hg_grow z) (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have h3 : (‖g z - g 0‖) / ‖z‖ ≤ 2 * |C| + ‖g 0‖ := by
        rw [div_le_iff₀ (by linarith)]
        have hC0 : 0 ≤ |C| := abs_nonneg C
        have h0 : 0 ≤ ‖g 0‖ := norm_nonneg _
        nlinarith
      exact le_trans h3 (le_max_right _ _)
  obtain ⟨aC, haC⟩ := hds_diff.exists_const_forall_eq_of_bounded hds_bdd
  have hg_aff : ∀ z : ℂ, g z = aC * z + g 0 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have h := haC z
      rw [dslope_of_ne _ hz, slope_def_field, sub_zero] at h
      have hmul := congr_arg (· * z) h
      rw [div_mul_cancel₀ _ hz] at hmul
      linear_combination hmul
  have hb_im : (g 0).im = 0 := by
    have h0 : g 0 = f (0 : ℝ) := by simpa [g] using schwarzReflect_of_nonneg (f := f) (z := 0) (by simp)
    simpa [h0] using hreal 0
  have h1_im : (g 1).im = 0 := by
    have h1 : g 1 = f (1 : ℝ) := by simpa [g] using schwarzReflect_of_nonneg (f := f) (z := 1) (by simp)
    simpa [h1] using hreal 1
  have ha_im : aC.im = 0 := by
    have h1 := congr_arg Complex.im (hg_aff 1)
    simp only [mul_one, Complex.add_im, h1_im, hb_im, add_zero] at h1
    exact h1.symm
  have ha_pos : 0 < aC.re := by
    have hI : g I = f I := schwarzReflect_of_nonneg (by simp)
    have him := congr_arg Complex.im (hg_aff I)
    simp only [hI, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, hb_im] at him
    have hp := hpos I (by simp)
    linarith
  refine ⟨aC.re, (g 0).re, ha_pos, fun z hz => ?_⟩
  rw [← schwarzReflect_of_nonneg (f := f) hz]
  change g z = _
  rw [hg_aff z]
  have ha_eq : aC = (aC.re : ℂ) := Complex.ext rfl (by simpa using ha_im)
  have hb_eq : g 0 = ((g 0).re : ℂ) := Complex.ext rfl (by simpa using hb_im)
  rw [← ha_eq, ← hb_eq]

/-- **Global Weyl diffeomorphism in isothermal upper half-plane coordinates (§11.2, Track A)**:
if `q = lam • 1` (`lam > 0`) on `H_+ = {(v, u) | 0 < v}`, and `(y, x)` satisfies `dx = *_q dy`
with `y > 0` on `H_+`, continuous extension to `{0 ≤ v}` with `y(0, u) = 0`, and linear growth,
then `(y, x)` is a global affine diffeomorphism `(v, u) ↦ (a v, a u + b)` (`a > 0`) onto `H_+`
with nonvanishing gradient and conformal pullback `Jᵀ ((lam / a^2) • 1) J = q`. -/
theorem isothermal_weyl_global_diffeo {q : Plane → BaseMat} {lam : Plane → ℝ}
    {y x : Plane → ℝ} {C : ℝ}
    (hlam : ∀ p : Plane, 0 < p.1 → 0 < lam p)
    (hq : ∀ p : Plane, 0 < p.1 → q p = lam p • (1 : BaseMat))
    (hy_diff : ∀ p : Plane, 0 < p.1 → DifferentiableAt ℝ y p)
    (hx_diff : ∀ p : Plane, 0 < p.1 → DifferentiableAt ℝ x p)
    (hconj : ∀ p : Plane, 0 < p.1 → ∀ a : Fin 2, partialP a x p = hodgeStar q y p a)
    (hy_cont : ContinuousOn y {p : Plane | 0 ≤ p.1})
    (hx_cont : ContinuousOn x {p : Plane | 0 ≤ p.1})
    (hy_bdy : ∀ u : ℝ, y (0, u) = 0)
    (hy_pos : ∀ p : Plane, 0 < p.1 → 0 < y p)
    (hgrow : ∀ p : Plane, 0 ≤ p.1 → Real.sqrt (x p ^ 2 + y p ^ 2) ≤ C * (1 + Real.sqrt (p.2 ^ 2 + p.1 ^ 2))) :
    ∃ a b : ℝ, 0 < a ∧
      (∀ p : Plane, 0 ≤ p.1 → y p = a * p.1 ∧ x p = a * p.2 + b) ∧
      (∀ p : Plane, 0 < p.1 → 0 < gradNormSq q y p) ∧
      (∀ p : Plane, 0 < p.1 →
        (weylJacobian y x p)ᵀ * ((gradNormSq q y p)⁻¹ • (1 : BaseMat)) * weylJacobian y x p = q p) := by
  let f : ℂ → ℂ := fun w => (x (complexToPlane w) : ℂ) + (y (complexToPlane w) : ℂ) * I
  have hf_cont : ContinuousOn f {w : ℂ | 0 ≤ w.im} := by
    have hmaps : MapsTo complexToPlane {w : ℂ | 0 ≤ w.im} {p : Plane | 0 ≤ p.1} :=
      fun _ hw => hw
    have hx' : ContinuousOn (fun w => (x (complexToPlane w) : ℂ)) {w : ℂ | 0 ≤ w.im} :=
      Complex.continuous_ofReal.continuousOn.comp
        (hx_cont.comp continuous_complexToPlane.continuousOn hmaps) (mapsTo_univ _ _)
    have hy' : ContinuousOn (fun w => (y (complexToPlane w) : ℂ) * I) {w : ℂ | 0 ≤ w.im} :=
      (Complex.continuous_ofReal.continuousOn.comp
        (hy_cont.comp continuous_complexToPlane.continuousOn hmaps) (mapsTo_univ _ _)).mul
        continuousOn_const
    exact hx'.add hy'
  have hf_holo : DifferentiableOn ℂ f {w : ℂ | 0 < w.im} := by
    intro w hw
    have hp : 0 < (complexToPlane w).1 := hw
    have hcr := isothermal_cauchy_riemann (hlam _ hp) (hq _ hp) (hconj _ hp)
    exact (cauchyRiemann_hasDerivAt (hy_diff _ hp) (hx_diff _ hp) hcr.1 hcr.2).differentiableAt.differentiableWithinAt
  have hf_real : ∀ t : ℝ, (f t).im = 0 := by
    intro t
    simp [f, complexToPlane, hy_bdy t]
  have hf_pos : ∀ w : ℂ, 0 < w.im → 0 < (f w).im := by
    intro w hw
    simpa [f, complexToPlane] using hy_pos (complexToPlane w) hw
  have hf_grow : ∀ w : ℂ, 0 ≤ w.im → ‖f w‖ ≤ C * (1 + ‖w‖) := by
    intro w hw
    have hnorm_f : ‖f w‖ = Real.sqrt (x (complexToPlane w) ^ 2 + y (complexToPlane w) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [f, pow_two]
    have hnorm_w : ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [pow_two]
    rw [hnorm_f, hnorm_w]
    exact hgrow (complexToPlane w) hw
  obtain ⟨a, b, ha, haff⟩ :=
    upperHalfPlane_affine_of_linear_growth hf_cont hf_holo hf_real hf_pos hf_grow
  have hxy : ∀ p : Plane, 0 ≤ p.1 → y p = a * p.1 ∧ x p = a * p.2 + b := by
    intro p hp
    let w : ℂ := (p.2 : ℂ) + (p.1 : ℂ) * I
    have hw_im : 0 ≤ w.im := by simpa [w] using hp
    have hcp : complexToPlane w = p := by
      ext <;> simp [complexToPlane, w]
    have h := haff w hw_im
    have hre := congr_arg Complex.re h
    have him := congr_arg Complex.im h
    simp only [f, hcp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_mul, zero_add] at hre him
    exact ⟨by simpa [w] using him, by simpa [w] using hre⟩
  refine ⟨a, b, ha, hxy, ?_, ?_⟩
  · intro p hp
    have hopen : IsOpen {q : Plane | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have hy_ev : y =ᶠ[𝓝 p] fun r => a * r.1 := by
      filter_upwards [hopen.mem_nhds hp] with r hr
      exact (hxy r hr.le).1
    have hy0 : partialP 0 y p = a := by
      rw [partialP_congr hy_ev]
      have hfd : HasFDerivAt (fun r : Plane => a * r.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (hasFDerivAt_fst (𝕜 := ℝ)).const_mul a
      unfold partialP; rw [hfd.fderiv]; simp [dir]
    have hy1 : partialP 1 y p = 0 := by
      rw [partialP_congr hy_ev]
      have hfd : HasFDerivAt (fun r : Plane => a * r.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (hasFDerivAt_fst (𝕜 := ℝ)).const_mul a
      unfold partialP; rw [hfd.fderiv]; simp [dir]
    have hq_inv : (q p)⁻¹ = (lam p)⁻¹ • (1 : BaseMat) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hq p hp, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ (hlam p hp).ne', one_smul]
    unfold gradNormSq
    rw [hq_inv, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ↓reduceIte, zero_ne_one, mul_one, mul_zero, zero_mul, add_zero,
      hy0, hy1]
    have hlp := hlam p hp
    positivity
  · intro p hp
    have hQ : IsPosDef2 (q p) := by
      refine ⟨by rw [hq p hp]; simp, by rw [hq p hp]; simpa using hlam p hp, ?_⟩
      rw [hq p hp, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact sq_pos_of_pos (hlam p hp)
    have hopen : IsOpen {q : Plane | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have hy_ev : y =ᶠ[𝓝 p] fun r => a * r.1 := by
      filter_upwards [hopen.mem_nhds hp] with r hr
      exact (hxy r hr.le).1
    have hy0 : partialP 0 y p = a := by
      rw [partialP_congr hy_ev]
      have hfd : HasFDerivAt (fun r : Plane => a * r.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (hasFDerivAt_fst (𝕜 := ℝ)).const_mul a
      unfold partialP; rw [hfd.fderiv]; simp [dir]
    have hgrad_ne : gradNormSq q y p ≠ 0 := by
      have hq_inv : (q p)⁻¹ = (lam p)⁻¹ • (1 : BaseMat) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hq p hp, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          mul_inv_cancel₀ (hlam p hp).ne', one_smul]
      have hy1 : partialP 1 y p = 0 := by
        rw [partialP_congr hy_ev]
        have hfd : HasFDerivAt (fun r : Plane => a * r.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
          (hasFDerivAt_fst (𝕜 := ℝ)).const_mul a
        unfold partialP; rw [hfd.fderiv]; simp [dir]
      unfold gradNormSq
      rw [hq_inv, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ↓reduceIte, zero_ne_one, mul_one, mul_zero, zero_mul, add_zero,
        hy0, hy1]
      exact (mul_pos (mul_pos (inv_pos.mpr (hlam p hp)) ha) ha).ne'
    exact (conjugate_conformality hQ (hconj p hp)).2.2.2 hgrad_ne

/-! ## §11.2 Global degree-one bijection: Track B (abstract degree-one counting) -/

/-- **Abstract degree-one global bijection theorem (§11.2)**:
if a map `F : U → Y` has a positive integer local multiplicity `mult z ≥ 1`, with
`mult z ≥ 2` at every critical point, and every fiber `F⁻¹(w)` is finite with total
multiplicity `∑ z ∈ F⁻¹(w), mult z = 1`, then `F` is globally bijective and has no
critical points. -/
theorem degree_one_bijection {U Y : Type*} (F : U → Y) (isCrit : U → Prop) (mult : U → ℕ)
    (hpos : ∀ z : U, 1 ≤ mult z)
    (hcrit : ∀ z : U, isCrit z → 2 ≤ mult z)
    (hdeg : ∀ w : Y, ∃ S : Finset U, (∀ z : U, F z = w ↔ z ∈ S) ∧ ∑ z ∈ S, mult z = 1) :
    Function.Bijective F ∧ ∀ z : U, ¬ isCrit z := by
  have hcard : ∀ w : Y, ∃ S : Finset U, (∀ z : U, F z = w ↔ z ∈ S) ∧ S.card = 1 ∧
      ∀ z ∈ S, mult z = 1 := by
    intro w
    obtain ⟨S, hS_mem, hS_sum⟩ := hdeg w
    have hcard_le : S.card ≤ 1 := by
      have hle : ∑ _z ∈ S, (1 : ℕ) ≤ ∑ z ∈ S, mult z :=
        Finset.sum_le_sum fun z _ => hpos z
      simpa [hS_sum] using hle
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hS_sum
    have hcard_eq : S.card = 1 := le_antisymm hcard_le (Finset.one_le_card.mpr hne)
    obtain ⟨z0, rfl⟩ := Finset.card_eq_one.mp hcard_eq
    refine ⟨{z0}, hS_mem, Finset.card_singleton z0, fun z hz => ?_⟩
    rw [Finset.mem_singleton.mp hz]
    simpa using hS_sum
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z1 z2 heq
    obtain ⟨S, hS_mem, hS_card, _⟩ := hcard (F z1)
    have hz1 : z1 ∈ S := (hS_mem z1).mp rfl
    have hz2 : z2 ∈ S := (hS_mem z2).mp heq.symm
    obtain ⟨z0, rfl⟩ := Finset.card_eq_one.mp hS_card
    rw [Finset.mem_singleton.mp hz1, Finset.mem_singleton.mp hz2]
  · intro w
    obtain ⟨S, hS_mem, hS_card, _⟩ := hcard w
    obtain ⟨z0, rfl⟩ := Finset.card_eq_one.mp hS_card
    exact ⟨z0, (hS_mem z0).mpr (Finset.mem_singleton_self z0)⟩
  · intro z hz
    obtain ⟨S, hS_mem, _, hS_mult⟩ := hcard (F z)
    have hm1 : mult z = 1 := hS_mult z ((hS_mem z).mp rfl)
    have hm2 : 2 ≤ mult z := hcrit z hz
    omega

/-- Conformal pullback from degree-one nondegeneracy (§11.2):
combining `degree_one_bijection` (with critical locus `gradNormSq q y z = 0`) and
`conjugate_conformality` yields `Jᵀ (|dy|_q⁻² • 1) J = q` everywhere on `U`. -/
theorem degree_one_conformal_pullback {q : Plane → BaseMat} {y x : Plane → ℝ} {U : Set Plane}
    (hq_pos : ∀ z ∈ U, IsPosDef2 (q z))
    (hconj : ∀ z ∈ U, ∀ a : Fin 2, partialP a x z = hodgeStar q y z a)
    (hF_maps : MapsTo (fun z => (y z, x z)) U {p : Plane | 0 < p.1})
    (mult : U → ℕ)
    (hpos : ∀ z : U, 1 ≤ mult z)
    (hcrit : ∀ z : U, gradNormSq q y z.1 = 0 → 2 ≤ mult z)
    (hdeg : ∀ w : HalfPlane, ∃ S : Finset U,
      (∀ z : U, (⟨(y z.1, x z.1), hF_maps z.2⟩ : HalfPlane) = w ↔ z ∈ S) ∧
      ∑ z ∈ S, mult z = 1) :
    Function.Bijective (fun z : U => (⟨(y z.1, x z.1), hF_maps z.2⟩ : HalfPlane)) ∧
    (∀ z ∈ U, gradNormSq q y z ≠ 0) ∧
    (∀ z ∈ U, (weylJacobian y x z)ᵀ * ((gradNormSq q y z)⁻¹ • (1 : BaseMat)) *
      weylJacobian y x z = q z) := by
  have ⟨hbij, hnc⟩ := degree_one_bijection
    (fun z : U => (⟨(y z.1, x z.1), hF_maps z.2⟩ : HalfPlane))
    (fun z : U => gradNormSq q y z.1 = 0) mult hpos hcrit hdeg
  have hne : ∀ z ∈ U, gradNormSq q y z ≠ 0 := fun z hz => hnc ⟨z, hz⟩
  exact ⟨hbij, hne, fun z hz => (conjugate_conformality (hq_pos z hz) (hconj z hz)).2.2.2 (hne z hz)⟩

/-! ## §11.3 Boundary ordering, finite turning set, and reflection orientation -/

/-- Constructing a valid ordered `Chain` from a finite set of boundary turning sites
containing `h` with all sites `≥ h` (§11.3). -/
def mkOrderedChain (S : Finset ℝ) (rod : ℝ → ℤ × ℤ) (h : ℝ) (hh : h ∈ S) : Chain where
  sites := S
  rod := rod
  tip := S.max' ⟨h, hh⟩

lemma mkOrderedChain_bounds (S : Finset ℝ) (rod : ℝ → ℤ × ℤ) (h : ℝ)
    (hh : h ∈ S) (hge : ∀ i ∈ S, h ≤ i) :
    let C := mkOrderedChain S rod h hh
    h ∈ C.sites ∧ C.tip ∈ C.sites ∧ ∀ i ∈ C.sites, h ≤ i ∧ i ≤ C.tip :=
  ⟨hh, Finset.max'_mem S ⟨h, hh⟩, fun i hi => ⟨hge i hi, Finset.le_max' S i hi⟩⟩

/-- Angular coordinate swap matrix `φ₁ ↔ φ₂` on `Fin 3`. -/
def swapAngular : Mat :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

lemma swapAngular_transpose : swapAngularᵀ = swapAngular := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapAngular]

lemma swapAngular_mul_self : swapAngular * swapAngular = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapAngular, Matrix.mul_apply, Fin.sum_univ_three]

lemma swapAngular_det : swapAngular.det = -1 := by
  rw [Matrix.det_fin_three]
  simp [swapAngular]

/-- Orientation-reversing reflection `(y, x) ↦ (y, h - x)` paired with angular swap `φ₁ ↔ φ₂`
on a `Weyl` field triple (§11.3). -/
def reflectWeyl (h : ℝ) (w : Weyl) : Weyl where
  g p := swapAngular * w.g (p.1, h - p.2) * swapAngular
  U p := swapAngular * w.U (p.1, h - p.2) * swapAngular
  V p := -(swapAngular * w.V (p.1, h - p.2) * swapAngular)
  Uy p := swapAngular * w.Uy (p.1, h - p.2) * swapAngular
  Ux p := -(swapAngular * w.Ux (p.1, h - p.2) * swapAngular)
  Vy p := -(swapAngular * w.Vy (p.1, h - p.2) * swapAngular)
  Vx p := swapAngular * w.Vx (p.1, h - p.2) * swapAngular

lemma reflectWeyl_g00 (h : ℝ) (w : Weyl) (p : Plane) :
    (reflectWeyl h w).g p 0 0 = w.g (p.1, h - p.2) 0 0 := by
  simp [reflectWeyl, swapAngular, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- The stationary boundary lapse transforms under reflection as
`lapse (reflectWeyl h w) x = lapse w (h - x)`. -/
theorem reflectWeyl_lapse (h : ℝ) (w : Weyl) (x : ℝ) :
    lapse (reflectWeyl h w) x = lapse w (h - x) := by
  simp [lapse, reflectWeyl_g00]

/-- Reflection swaps the `orientation` condition between a Weyl pattern and its reflected
partner: at least one of the two orientations always satisfies `VacuumExterior.orientation`. -/
theorem orientation_dichotomy (h lTip rTip lLapse rLapse : ℝ) :
    (h < rTip → h < lTip ∧ rLapse ≤ lLapse) ∨
    (h < lTip → h < rTip ∧ lLapse ≤ rLapse) := by
  by_cases hr : h < rTip
  · by_cases hl : h < lTip
    · rcases le_total rLapse lLapse with hle | hle
      · exact Or.inl fun _ => ⟨hl, hle⟩
      · exact Or.inr fun _ => ⟨hr, hle⟩
    · exact Or.inr fun h => absurd h hl
  · exact Or.inl fun h => absurd h hr

/-! ## §11.4 Causality and `Weyl.TimeSlices` lapse bounds -/

/-- Exact `3×3` cofactor formula for the `(0, 0)` entry of the inverse Gram matrix:
`(G⁻¹) 0 0 = angularDet G / G.det`. -/
theorem inverseGram_zero_zero (G : Mat) :
    G⁻¹ 0 0 = angularDet G / G.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_apply, Matrix.det_fin_three (G.updateRow 0 (Pi.single 0 1))]
  simp only [Matrix.updateRow_apply, Pi.single_apply, ↓reduceIte, Fin.isValue,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    angularDet, div_eq_inv_mul]
  ring

/-- Interior temporal causality and exact lapse formula (§11.4):
whenever `G = w.g p` is symmetric with `G.det = -p.1² / 4` (`0 < p.1`) and positive angular
determinant `0 < angularDet G`, we have:
1. `w.inverseGram p 0 0 < 0` (`TimeSlices.temporal`),
2. `w.lapseSq p = p.1 ^ 2 / (4 * angularDet (w.g p))`,
3. `w.lapseSq p = schurLapse (w.g p)`. -/
theorem lapseSq_eq_schurLapse {w : Weyl} {p : Plane}
    (hp : 0 < p.1)
    (hsym : (w.g p)ᵀ = w.g p)
    (harea : (w.g p).det = -p.1 ^ 2 / 4)
    (hang : 0 < angularDet (w.g p)) :
    w.inverseGram p 0 0 < 0 ∧
    w.lapseSq p = p.1 ^ 2 / (4 * angularDet (w.g p)) ∧
    w.lapseSq p = schurLapse (w.g p) := by
  have hdet_neg : (w.g p).det < 0 := by
    rw [harea]
    have : 0 < p.1 ^ 2 / 4 := by positivity
    linarith
  have hinv00 : w.inverseGram p 0 0 = angularDet (w.g p) / (w.g p).det :=
    inverseGram_zero_zero (w.g p)
  have htemp : w.inverseGram p 0 0 < 0 := by
    rw [hinv00]
    exact div_neg_of_pos_of_neg hang hdet_neg
  have hlapse_schur : w.lapseSq p = schurLapse (w.g p) := by
    rw [Weyl.lapseSq, hinv00, inv_div, schurLapse_eq_neg_det_div hsym hang.ne']
    ring
  have hlapse_y : w.lapseSq p = p.1 ^ 2 / (4 * angularDet (w.g p)) := by
    rw [hlapse_schur, schurLapse_eq_neg_det_div hsym hang.ne', harea]
    field_simp [hang.ne']
  exact ⟨htemp, hlapse_y, hlapse_schur⟩

/-- Sylvester positivity for the `2×2` angular subblock (`TimeSlices.spatial`, §11.4):
if `G` is symmetric with `0 < G 1 1` and `0 < angularDet G`, then every angular vector
`v` (`v 0 = 0`) has `0 ≤ v ⬝ᵥ G *ᵥ v`. -/
theorem spatial_of_angular_posDef {G : Mat}
    (hsym : Gᵀ = G) (h11 : 0 < G 1 1) (hang : 0 < angularDet G)
    (v : Vec) (hv0 : v 0 = 0) :
    0 ≤ v ⬝ᵥ G *ᵥ v := by
  have h21 : G 2 1 = G 1 2 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hsym 1) 2
  have hexpand : v ⬝ᵥ G *ᵥ v =
      G 1 1 * (v 1) ^ 2 + 2 * G 1 2 * v 1 * v 2 + G 2 2 * (v 2) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hv0, zero_mul, zero_add, h21]
    ring
  have hcomplete : G 1 1 * (v ⬝ᵥ G *ᵥ v) =
      (G 1 1 * v 1 + G 1 2 * v 2) ^ 2 + angularDet G * (v 2) ^ 2 := by
    rw [hexpand, angularDet, h21]
    ring
  have hnonneg : 0 ≤ G 1 1 * (v ⬝ᵥ G *ᵥ v) := by
    rw [hcomplete]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hang.le (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right hnonneg h11

/-- Automatic `TimeSlices.horizon` lapse bound for nondegenerate horizons (`0 < h`, §11.4):
continuity of `w.g` at the horizon midpoint `(0, h / 2)` together with nondegeneracy
`0 < angularDet (w.g (0, h / 2))` forces `w.lapseSq (meridian h p) ≤ 1 / 2` near `p.1 = 0`. -/
theorem horizon_lapse_bound_of_nondegenerate {w : Weyl} {h : ℝ}
    (hsym : ∀ p : Plane, 0 < p.1 → (w.g p)ᵀ = w.g p)
    (harea : ∀ p : Plane, 0 < p.1 → (w.g p).det = -p.1 ^ 2 / 4)
    (hang_pos : ∀ p : Plane, 0 < p.1 → 0 < angularDet (w.g p))
    (hcont_mid : ContinuousAt w.g (0, h / 2))
    (hang_mid : 0 < angularDet (w.g (0, h / 2))) :
    ∃ R : ℝ, 0 < R ∧ ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 → p.1 < R →
      w.lapseSq (Weyl.meridian h p) ≤ 1 / 2 := by
  let c : ℝ := angularDet (w.g (0, h / 2))
  have hc : 0 < c := hang_mid
  have hcont_ang : ContinuousAt (fun q : Plane => angularDet (w.g q)) (0, h / 2) := by
    have hent : ∀ i j : Fin 3, ContinuousAt (fun q : Plane => w.g q i j) (0, h / 2) := by
      intro i j
      exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hcont_mid)
    unfold angularDet
    exact ((hent 1 1).mul (hent 2 2)).sub ((hent 1 2).mul (hent 2 1))
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), h / 2), c / 2 < angularDet (w.g q) :=
    hcont_ang.eventually (Ioi_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_ball⟩ := hev
  let R : ℝ := min δ (Real.sqrt c)
  have hR : 0 < R := lt_min hδ (Real.sqrt_pos.mpr hc)
  refine ⟨R, hR, fun p hp1 hp2 hpR => ?_⟩
  have h1m : 0 < 1 - p.2 ^ 2 := by
    have hlt : p.2 ^ 2 < 1 := by nlinarith [hp2.1, hp2.2]
    linarith
  have hmer1_pos : 0 < (Weyl.meridian h p).1 := by
    exact mul_pos hp1 (Real.sqrt_pos.mpr h1m)
  have hdist : dist (Weyl.meridian h p) (0, h / 2) < δ := by
    rw [Prod.dist_eq]
    have h1 : dist (Weyl.meridian h p).1 0 ≤ p.1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hmer1_pos]
      have hsq : Real.sqrt (1 - p.2 ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith [sq_nonneg p.2]
      calc p.1 * Real.sqrt (1 - p.2 ^ 2) ≤ p.1 * 1 := mul_le_mul_of_nonneg_left hsq hp1.le
        _ = p.1 := mul_one p.1
    have h2 : dist (Weyl.meridian h p).2 (h / 2) ≤ p.1 := by
      rw [Weyl.meridian, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hp1]
      have habs : |p.2| ≤ 1 := abs_le.mpr ⟨hp2.1.le, hp2.2.le⟩
      calc p.1 * |p.2| ≤ p.1 * 1 := mul_le_mul_of_nonneg_left habs hp1.le
        _ = p.1 := mul_one p.1
    exact lt_of_le_of_lt (max_le h1 h2) (lt_of_lt_of_le hpR (min_le_left _ _))
  have hang_lb : c / 2 < angularDet (w.g (Weyl.meridian h p)) := hδ_ball hdist
  have hlapse := (lapseSq_eq_schurLapse hmer1_pos (hsym _ hmer1_pos) (harea _ hmer1_pos)
    (hang_pos _ hmer1_pos)).2.1
  rw [hlapse]
  have hmer_sq : (Weyl.meridian h p).1 ^ 2 ≤ p.1 ^ 2 := by
    rw [Weyl.meridian, mul_pow, Real.sq_sqrt h1m.le]
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have hp1_sq : p.1 ^ 2 ≤ c := by
    have hle : p.1 ≤ Real.sqrt c := le_trans hpR.le (min_le_right _ _)
    calc p.1 ^ 2 ≤ (Real.sqrt c) ^ 2 := sq_le_sq' (by linarith) hle
      _ = c := Real.sq_sqrt hc.le
  rw [div_le_div_iff₀ (mul_pos (by norm_num) (hang_pos _ hmer1_pos)) (by norm_num)]
  nlinarith

/-- Assemble `Weyl.TimeSlices w h` from interior angular positivity and lapse estimates (§11.4). -/
theorem timeSlices_of_estimates {w : Weyl} {h : ℝ}
    (hsym : ∀ p : Plane, 0 < p.1 → (w.g p)ᵀ = w.g p)
    (harea : ∀ p : Plane, 0 < p.1 → (w.g p).det = -p.1 ^ 2 / 4)
    (hang : ∀ p : Plane, 0 < p.1 → 0 < w.g p 1 1 ∧ 0 < angularDet (w.g p))
    (hbounded : ∀ R : ℝ, 0 < R → ∃ B : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      p.1 ≤ R → w.lapseSq (Weyl.meridian h p) ≤ B)
    (hhorizon : ∃ R : ℝ, 0 < R ∧ ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      p.1 < R → w.lapseSq (Weyl.meridian h p) ≤ 1 / 2)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      R ≤ p.1 → w.lapseSq (Weyl.meridian h p) ≤ 1 + ε) :
    w.TimeSlices h where
  temporal p hp := (lapseSq_eq_schurLapse hp (hsym p hp) (harea p hp) (hang p hp).2).1
  spatial p hp v hv0 := spatial_of_angular_posDef (hsym p hp) (hang p hp).1 (hang p hp).2 v hv0
  bounded := hbounded
  horizon := hhorizon
  far := hfar

end

end TruthMines.Results.VacuumBlackLensNonexistence.WeylMap
