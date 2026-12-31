module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.BoundaryTools
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Boundary Extension Tools for Open Rods, Axis Corners, and Horizons

Provides shared local-to-boundary analytic machinery consumed by `AxisBoundary.lean` and
`HorizonBoundary.lean`:

1. Raw Weyl boundary extension `orbitMapRaw` and symmetric raw Gram field `gramRaw` with
   two-sided even matching (`gramRaw_eventuallyEq_of_even`).
2. `exists_polar_rot` for rotating 2D Cartesian coordinates onto the positive first axis.
3. `halfPlane_diffeo_of_even_odd`: local `C^∞` odd-in-`r` / even-in-`r` diffeomorphism inversion
   at open axis rods and open nondegenerate horizon rods, yielding two-sided symmetric open
   half-box coverage and smooth factorization `Ψ(y, x).1 = y * α(y, x)`.
4. `quadrant_halfDisk_surj`: elementary polar blow-up + 1D IVT surjectivity showing that every
   2-reflection harmonic conjugate pair `(y_ext, x_ext)` at an axis-axis corner or nondegenerate
   horizon pole covers a full open half-disk `B((0, x₀), ρ) ∩ {y > 0}` from arbitrarily small
   positive quadrants `(0, ε) × (0, ε)`.
5. `axial_tangent_spacelike_on_slice`: any nonzero linear combination of `Φ₁, Φ₂` at a point of
   `S.slice ∩ S.exterior` is strictly spacelike via `S.sliceMarking.local_collar`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Finset Matrix MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## 1. Raw Weyl Orbit Map and Evenly Extended Raw Gram Field -/

/-- Raw Weyl orbit map extended to `S.M` as the `regularExterior S` limit of `weylMapB ∘ c1.proj`. -/
def orbitMapRaw {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) (p : S.M) : Plane :=
  limUnder (nhdsWithin p (regularExterior S)) (fun q => (weylMapB raw.nhc (c1.proj q)).1)

/-- Evenly reflected raw Killing Gram matrix on `Plane`, defined on `y ≠ 0` by
`c1.gramOnB (raw.weylInv (|y|, x))` and on `y = 0` by the right-hand limit from `{y > 0}`. -/
def gramRaw {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) (p : Plane) : Mat :=
  if p.1 ≠ 0 then c1.gramOnB (raw.weylInv (|p.1|, p.2))
  else limUnder (nhdsWithin p {q : Plane | 0 < q.1}) (fun q => c1.gramOnB (raw.weylInv q))

theorem gramRaw_pos {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : Plane} (hp : 0 < p.1) :
    gramRaw raw p = c1.gramOnB (raw.weylInv p) := by
  unfold gramRaw
  simp [hp.ne', abs_of_pos hp]

theorem gramRaw_even {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) (p : Plane) :
    gramRaw raw (-p.1, p.2) = gramRaw raw p := by
  unfold gramRaw
  by_cases h0 : p.1 = 0
  · have hp0 : (0, p.2) = p := Prod.ext h0.symm rfl
    simp [h0, hp0]
  · have hn0 : -p.1 ≠ 0 := neg_ne_zero.mpr h0
    simp [h0, hn0, abs_neg]

lemma nhdsWithin_pos_neBot (x : ℝ) : (𝓝[{q : Plane | 0 < q.1}] ((0 : ℝ), x)).NeBot := by
  rw [mem_closure_iff_nhdsWithin_neBot.symm, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(ε / 2, x), half_pos hε, ?_⟩
  rw [Prod.dist_eq]
  simp [Real.dist_eq, abs_of_pos (half_pos hε), half_lt_self hε, hε]

/-- If `c1.gramOnB ∘ raw.weylInv` tends to `G₀` as `q → (0, x₀)` within `{q | 0 < q.1}`, then
`gramRaw raw (0, x₀) = G₀`. -/
theorem gramRaw_eq_of_tendsto {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {x₀ : ℝ} {G₀ : Mat}
    (ht : Tendsto (fun q => c1.gramOnB (raw.weylInv q))
      (nhdsWithin (0, x₀) {q : Plane | 0 < q.1}) (𝓝 G₀)) :
    gramRaw raw (0, x₀) = G₀ := by
  have : (𝓝[{q : Plane | 0 < q.1}] ((0 : ℝ), x₀)).NeBot := nhdsWithin_pos_neBot x₀
  unfold gramRaw
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  exact ht.limUnder_eq

/-- Two-sided neighborhood matching for `gramRaw`: any continuous even `G_loc : Plane → Mat`
on a symmetric open box `(-a, a) × (c, d)` matching `c1.gramOnB ∘ raw.weylInv` on `y > 0`
equals `gramRaw raw` on the ENTIRE symmetric box. -/
theorem gramRaw_eqOn_of_even {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {a c d : ℝ} (_ha : 0 < a) {G_loc : Plane → Mat}
    (hG_cont : ContinuousOn G_loc (Ioo (-a) a ×ˢ Ioo c d))
    (hG_even : ∀ p ∈ Ioo (-a) a ×ˢ Ioo c d, G_loc (-p.1, p.2) = G_loc p)
    (hG_pos : ∀ p ∈ Ioo 0 a ×ˢ Ioo c d, G_loc p = c1.gramOnB (raw.weylInv p)) :
    EqOn (gramRaw raw) G_loc (Ioo (-a) a ×ˢ Ioo c d) := by
  let W : Set Plane := Ioo (-a) a ×ˢ Ioo c d
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  rintro ⟨y, x⟩ ⟨hy, hx⟩
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · have hpos' : 0 < -y := neg_pos.mpr hneg
    have hmem_pos : (-y, x) ∈ Ioo 0 a ×ˢ Ioo c d := ⟨⟨hpos', by linarith [hy.1]⟩, hx⟩
    rw [← gramRaw_even raw (y, x), gramRaw_pos raw hpos', ← hG_pos (-y, x) hmem_pos,
      hG_even (y, x) ⟨hy, hx⟩]
  · refine gramRaw_eq_of_tendsto raw ?_
    have hcont_at : ContinuousAt G_loc (0, x) := hG_cont.continuousAt (hW_open.mem_nhds ⟨hy, hx⟩)
    refine (hcont_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds ⟨hy, hx⟩), self_mem_nhdsWithin] with q hqW hqpos
    exact hG_pos q ⟨⟨hqpos, hqW.1.2⟩, hqW.2⟩
  · exact (gramRaw_pos raw hpos).trans (hG_pos (y, x) ⟨⟨hpos, hy.2⟩, hx⟩).symm

/-- Rotate any nonzero 2D point `(a, b)` onto `(√(a² + b²), 0)`. -/
theorem exists_polar_rot (a b : ℝ) (hr : 0 < Real.sqrt (a ^ 2 + b ^ 2)) :
    ∃ θ : ℝ,
      Real.cos θ * a - Real.sin θ * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      Real.sin θ * a + Real.cos θ * b = 0 := by
  set R := Real.sqrt (a ^ 2 + b ^ 2)
  have hRsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  let c := a / R; let s := -b / R
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s]; field_simp [hr.ne']; linarith only [hRsq]
  have hc_le : |c| ≤ 1 := by
    have : c ^ 2 ≤ 1 := by nlinarith only [hcs, sq_nonneg s]
    rw [← sq_abs] at this; nlinarith only [this, abs_nonneg c]
  let θ := if 0 ≤ s then Real.arccos c else -Real.arccos c
  have hcos : Real.cos θ = c := by
    dsimp only [θ]; split_ifs
    · exact Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
    · rw [Real.cos_neg]; exact Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
  have hsin : Real.sin θ = s := by
    have hs_sq : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
    have h1mc : 1 - c ^ 2 = s ^ 2 := by linarith only [hcs]
    dsimp only [θ]; split_ifs with hs
    · rw [hs_sq, h1mc, Real.sqrt_sq hs]
    · rw [Real.sin_neg, hs_sq, h1mc, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hs), neg_neg]
  refine ⟨θ, ?_, ?_⟩
  · rw [hcos, hsin]; simp only [c, s]; field_simp [hr.ne']; linarith only [hRsq]
  · rw [hcos, hsin]; simp only [c, s]; field_simp [hr.ne']; ring

/-! ## 2. Local Even/Odd Boundary Diffeomorphism Inversion -/

private lemma fderiv_plane_eval {F : Plane → Plane} {z : Plane} (hF : DifferentiableAt ℝ F z)
    (v : Plane) :
    let J := WeylMap.weylJacobian (fun u => (F u).1) (fun u => (F u).2) z
    fderiv ℝ F z v = (J 0 0 * v.1 + J 0 1 * v.2, J 1 0 * v.1 + J 1 1 * v.2) := by
  intro J
  have hv : v = v.1 • dir 0 + v.2 • dir 1 := by ext <;> simp [dir]
  have h1 : (fderiv ℝ F z v).1 = fderiv ℝ (fun u => (F u).1) z v :=
    (congrArg (fun L => L v)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv).symm
  have h2 : (fderiv ℝ F z v).2 = fderiv ℝ (fun u => (F u).2) z v :=
    (congrArg (fun L => L v)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv).symm
  apply Prod.ext
  · rw [h1]; conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [J, WeylMap.weylJacobian, WeylMap.partialP, mul_comm]
  · rw [h2]; conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [J, WeylMap.weylJacobian, WeylMap.partialP, mul_comm]

private lemma fderiv_equiv_of_weylJacobian_ne_zero {F : Plane → Plane} {z : Plane}
    (hF : DifferentiableAt ℝ F z)
    (hdet : (WeylMap.weylJacobian (fun u => (F u).1) (fun u => (F u).2) z).det ≠ 0) :
    ∃ L : Plane ≃L[ℝ] Plane, (L : Plane →L[ℝ] Plane) = fderiv ℝ F z := by
  let J := WeylMap.weylJacobian (fun u => (F u).1) (fun u => (F u).2) z
  have hdet' : J 0 0 * J 1 1 - J 0 1 * J 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hdet
  have hinj : Function.Injective (fderiv ℝ F z) := by
    have hker : ∀ v : Plane, fderiv ℝ F z v = 0 → v = 0 := by
      intro v hv
      rw [fderiv_plane_eval hF v] at hv
      have h1 : J 0 0 * v.1 + J 0 1 * v.2 = 0 := congrArg Prod.fst hv
      have h2 : J 1 0 * v.1 + J 1 1 * v.2 = 0 := congrArg Prod.snd hv
      have hv1 : (J 0 0 * J 1 1 - J 0 1 * J 1 0) * v.1 = 0 := by
        calc (J 0 0 * J 1 1 - J 0 1 * J 1 0) * v.1
            = J 1 1 * (J 0 0 * v.1 + J 0 1 * v.2) - J 0 1 * (J 1 0 * v.1 + J 1 1 * v.2) := by ring
          _ = 0 := by rw [h1, h2]; ring
      have hv2 : (J 0 0 * J 1 1 - J 0 1 * J 1 0) * v.2 = 0 := by
        calc (J 0 0 * J 1 1 - J 0 1 * J 1 0) * v.2
            = J 0 0 * (J 1 0 * v.1 + J 1 1 * v.2) - J 1 0 * (J 0 0 * v.1 + J 0 1 * v.2) := by ring
          _ = 0 := by rw [h1, h2]; ring
      exact Prod.ext ((mul_eq_zero.mp hv1).resolve_left hdet')
        ((mul_eq_zero.mp hv2).resolve_left hdet')
    intro u v huv
    exact sub_eq_zero.mp (hker (u - v) (by rw [map_sub, huv, sub_self]))
  have hsurj : Function.Surjective (fderiv ℝ F z) :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ F z)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj), rfl⟩

/-- **Local even/odd boundary diffeomorphism inversion**:
given smooth `y_ext` (odd in `r`) and `x_ext` (even in `r`) on `Q = (-a, a) × (c, d)` with
`∂_0 y_ext (0, z₀) > 0`, `∂_0 x_ext (0, z₀) = 0`, `∂_1 x_ext (0, z₀) ≠ 0`, and `y_ext > 0` on
`{r > 0}`, constructs a local `C^∞` inverse `Ψ` on a symmetric open box
`W = (-a', a') × (x₀ - b', x₀ + b')` (`x₀ = x_ext (0, z₀)`) satisfying
`Ψ(-y, x) = (-Ψ(y, x).1, Ψ(y, x).2)` and `Ψ(y, x).1 = y * α(y, x)` with `α` smooth and
`α(0, x₀) > 0`. -/
theorem halfPlane_diffeo_of_even_odd {a c d z₀ : ℝ} (ha : 0 < a) (hz₀ : z₀ ∈ Ioo c d)
    {y_ext x_ext : Plane → ℝ}
    (hy_sm : ContDiffOn ℝ ∞ y_ext (Ioo (-a) a ×ˢ Ioo c d))
    (hx_sm : ContDiffOn ℝ ∞ x_ext (Ioo (-a) a ×ˢ Ioo c d))
    (hy_odd : ∀ p ∈ Ioo (-a) a ×ˢ Ioo c d, y_ext (-p.1, p.2) = -y_ext p)
    (hx_even : ∀ p ∈ Ioo (-a) a ×ˢ Ioo c d, x_ext (-p.1, p.2) = x_ext p)
    (hy_pos : ∀ p ∈ Ioo 0 a ×ˢ Ioo c d, 0 < y_ext p)
    (hdy0 : 0 < WeylMap.partialP 0 y_ext (0, z₀))
    (hdx0 : WeylMap.partialP 0 x_ext (0, z₀) = 0)
    (hdx1 : WeylMap.partialP 1 x_ext (0, z₀) ≠ 0) :
    let x₀ := x_ext (0, z₀)
    ∃ (a' b' : ℝ) (Ψ : Plane → Plane) (α : Plane → ℝ),
      0 < a' ∧ 0 < b' ∧
      ContDiffOn ℝ ∞ Ψ (Ioo (-a') a' ×ˢ Ioo (x₀ - b') (x₀ + b')) ∧
      ContDiffOn ℝ ∞ α (Ioo (-a') a' ×ˢ Ioo (x₀ - b') (x₀ + b')) ∧
      0 < α (0, x₀) ∧
      Ψ (0, x₀) = (0, z₀) ∧
      (∀ q ∈ Ioo (-a') a' ×ˢ Ioo (x₀ - b') (x₀ + b'),
        Ψ q ∈ Ioo (-a) a ×ˢ Ioo c d ∧
        y_ext (Ψ q) = q.1 ∧ x_ext (Ψ q) = q.2 ∧
        Ψ (-q.1, q.2) = (-(Ψ q).1, (Ψ q).2) ∧
        (Ψ q).1 = q.1 * α q) ∧
      (∀ q ∈ Ioo 0 a' ×ˢ Ioo (x₀ - b') (x₀ + b'), 0 < (Ψ q).1) ∧
      (∃ r₁ δ₁ : ℝ, 0 < r₁ ∧ 0 < δ₁ ∧ r₁ ≤ a ∧ Ioo (z₀ - δ₁) (z₀ + δ₁) ⊆ Ioo c d ∧
        ∀ p ∈ Ioo (-r₁) r₁ ×ˢ Ioo (z₀ - δ₁) (z₀ + δ₁),
          (y_ext p, x_ext p) ∈ Ioo (-a') a' ×ˢ Ioo (x₀ - b') (x₀ + b') ∧
          Ψ (y_ext p, x_ext p) = p) := by
  intro x₀
  let Q : Set Plane := Ioo (-a) a ×ˢ Ioo c d
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have h0z₀ : (0, z₀) ∈ Q := ⟨⟨by linarith, ha⟩, hz₀⟩
  let Φ : Plane → Plane := fun p => (y_ext p, x_ext p)
  have hΦ_sm : ContDiffOn ℝ ∞ Φ Q := hy_sm.prodMk hx_sm
  have hΦ_at : ContDiffAt ℝ ∞ Φ (0, z₀) := hΦ_sm.contDiffAt (hQ_open.mem_nhds h0z₀)
  have hy0_zero : ∀ z ∈ Ioo c d, y_ext (0, z) = 0 := fun z hz => by
    have h := hy_odd (0, z) ⟨⟨by linarith, ha⟩, hz⟩; rw [neg_zero] at h; linarith
  have hΦ0 : Φ (0, z₀) = (0, x₀) := Prod.ext (hy0_zero z₀ hz₀) rfl
  have hdy1_zero : WeylMap.partialP 1 y_ext (0, z₀) = 0 := by
    have hev : (fun z => y_ext (0, z)) =ᶠ[𝓝 z₀] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz₀] with z hz using hy0_zero z hz
    have hd : HasDerivAt (fun z : ℝ => y_ext (0, z)) 0 z₀ :=
      (hasDerivAt_const z₀ (0 : ℝ)).congr_of_eventuallyEq hev
    have hlin : HasDerivAt (fun z : ℝ => ((0 : ℝ), z)) (dir 1) z₀ :=
      (hasDerivAt_const z₀ (0 : ℝ)).prodMk (hasDerivAt_id z₀)
    have hc := ((hy_sm.contDiffAt (hQ_open.mem_nhds h0z₀)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      z₀ hlin
    exact hc.unique hd
  have hJ0_det : (WeylMap.weylJacobian (fun u => (Φ u).1) (fun u => (Φ u).2) (0, z₀)).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change WeylMap.partialP 0 y_ext (0, z₀) * WeylMap.partialP 1 x_ext (0, z₀) -
      WeylMap.partialP 1 y_ext (0, z₀) * WeylMap.partialP 0 x_ext (0, z₀) ≠ 0
    rw [hdy1_zero, hdx0, mul_zero, sub_zero]
    exact mul_ne_zero hdy0.ne' hdx1
  obtain ⟨L, hL⟩ := fderiv_equiv_of_weylJacobian_ne_zero (hΦ_at.differentiableAt (by simp)) hJ0_det
  have hhas : HasFDerivAt Φ (L : Plane →L[ℝ] Plane) (0, z₀) := by
    rw [hL]; exact (hΦ_at.differentiableAt (by simp)).hasFDerivAt
  let ψ₀ := hΦ_at.toOpenPartialHomeomorph Φ hhas (by simp)
  have h0_src : (0, z₀) ∈ ψ₀.source := hΦ_at.mem_toOpenPartialHomeomorph_source hhas (by simp)
  have h0_tgt : (0, x₀) ∈ ψ₀.target := by rw [← hΦ0]; exact ψ₀.map_source h0_src
  -- Find an open neighborhood of `(0, z₀)` in `ψ₀.source ∩ Q` symmetric in `r` where `det J_Φ ≠ 0`
  have hdet_cont : ContinuousOn
      (fun u => (WeylMap.weylJacobian (fun p => (Φ p).1) (fun p => (Φ p).2) u).det) Q := by
    have hp : ∀ k : Fin 2, ∀ f : Plane → ℝ, ContDiffOn ℝ ∞ f Q →
        ContinuousOn (WeylMap.partialP k f) Q := fun k f hf u hu =>
      ((((hf.contDiffAt (hQ_open.mem_nhds hu)).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const).continuousAt).continuousWithinAt
    have hfn : (fun u => (WeylMap.weylJacobian (fun p => (Φ p).1) (fun p => (Φ p).2) u).det) =
        fun u => WeylMap.partialP 0 y_ext u * WeylMap.partialP 1 x_ext u -
          WeylMap.partialP 1 y_ext u * WeylMap.partialP 0 x_ext u := by
      funext u; simp [Matrix.det_fin_two, WeylMap.weylJacobian, Φ]
    rw [hfn]
    exact ((hp 0 y_ext hy_sm).mul (hp 1 x_ext hx_sm)).sub ((hp 1 y_ext hy_sm).mul (hp 0 x_ext hx_sm))
  let S_src : Set Plane := ψ₀.source ∩ Q ∩ (fun u => (WeylMap.weylJacobian (fun p => (Φ p).1) (fun p => (Φ p).2) u).det) ⁻¹' {0}ᶜ
  have hS_open : IsOpen S_src :=
    (ψ₀.open_source.inter hQ_open).inter
      (hdet_cont.isOpen_inter_preimage hQ_open isOpen_compl_singleton)
      |> fun h => by
        have heq : S_src = (ψ₀.source ∩ Q) ∩ (Q ∩ (fun u => (WeylMap.weylJacobian (fun p => (Φ p).1) (fun p => (Φ p).2) u).det) ⁻¹' {0}ᶜ) := by
          ext u; simp [S_src]; tauto
        rw [heq]; exact h
  have h0_S : (0, z₀) ∈ S_src := ⟨⟨h0_src, h0z₀⟩, hJ0_det⟩
  -- Shrink to a symmetric box `B_src = (-r₀, r₀) × (z₀ - δ₀, z₀ + δ₀) ⊆ S_src`
  obtain ⟨ρ₀, hρ₀, hball_S⟩ := Metric.isOpen_iff.mp hS_open (0, z₀) h0_S
  let B_src : Set Plane := Ioo (-ρ₀) ρ₀ ×ˢ Ioo (z₀ - ρ₀) (z₀ + ρ₀)
  have hB_open : IsOpen B_src := isOpen_Ioo.prod isOpen_Ioo
  have hB_sub : B_src ⊆ S_src := fun p hp => hball_S <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq, abs_lt] using hp.1,
      by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  let ψ : OpenPartialHomeomorph Plane Plane := ψ₀.restrOpen B_src hB_open
  have h0_ψsrc : (0, z₀) ∈ ψ.source := ⟨h0_src, ⟨by linarith, hρ₀⟩, ⟨by linarith, by linarith⟩⟩
  have h0_ψtgt : (0, x₀) ∈ ψ.target := by rw [← hΦ0]; exact ψ.map_source h0_ψsrc
  -- Smoothness of `ψ.symm` on `ψ.target`
  have hψ_symm_sm : ContDiffOn ℝ ∞ ψ.symm ψ.target := by
    intro q hq
    let p := ψ.symm q
    have hp_src : p ∈ ψ.source := ψ.map_target hq
    have hp_S : p ∈ S_src := hB_sub hp_src.2
    have hΦp : Φ p = q := ψ.right_inv hq
    have hΦ_p : ContDiffAt ℝ ∞ Φ p := hΦ_sm.contDiffAt (hQ_open.mem_nhds hp_S.1.2)
    obtain ⟨Lp, hLp⟩ := fderiv_equiv_of_weylJacobian_ne_zero (hΦ_p.differentiableAt (by simp)) hp_S.2
    have hhas_p : HasFDerivAt Φ (Lp : Plane →L[ℝ] Plane) p := by
      rw [hLp]; exact (hΦ_p.differentiableAt (by simp)).hasFDerivAt
    let ψ_p := hΦ_p.toOpenPartialHomeomorph Φ hhas_p (by simp)
    have hinv_p : ContDiffAt ℝ ∞ ψ_p.symm (Φ p) := hΦ_p.to_localInverse hhas_p (by simp)
    have hp_ψp : p ∈ ψ_p.source := hΦ_p.mem_toOpenPartialHomeomorph_source hhas_p (by simp)
    have hΦp_tgt : Φ p ∈ ψ_p.target := ψ_p.map_source hp_ψp
    have hsym_p : ψ_p.symm (Φ p) = p := ψ_p.left_inv hp_ψp
    have hev : ψ.symm =ᶠ[𝓝 q] ψ_p.symm := by
      rw [← hΦp]
      have hpre : ψ_p.symm ⁻¹' ψ.source ∈ 𝓝 (Φ p) :=
        (ψ_p.continuousOn_symm.continuousAt (ψ_p.open_target.mem_nhds hΦp_tgt)).preimage_mem_nhds
          (ψ.open_source.mem_nhds (by rwa [hsym_p]))
      filter_upwards [ψ_p.open_target.mem_nhds hΦp_tgt, hpre] with q' hq't hq's
      have h1 : ψ (ψ_p.symm q') = q' := ψ_p.right_inv hq't
      calc ψ.symm q' = ψ.symm (ψ (ψ_p.symm q')) := by rw [h1]
        _ = ψ_p.symm q' := ψ.left_inv hq's
    rw [hΦp] at hinv_p
    exact (hinv_p.congr_of_eventuallyEq hev).contDiffWithinAt
  -- Pick a symmetric box `W = (-a', a') × (x₀ - b', x₀ + b') ⊆ ψ.target`
  obtain ⟨ρ₁, hρ₁, hball_tgt⟩ := Metric.isOpen_iff.mp ψ.open_target (0, x₀) h0_ψtgt
  let W : Set Plane := Ioo (-ρ₁) ρ₁ ×ˢ Ioo (x₀ - ρ₁) (x₀ + ρ₁)
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hW_sub : W ⊆ ψ.target := fun q hq => hball_tgt <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq, abs_lt] using hq.1,
      by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hΨ_sm : ContDiffOn ℝ ∞ ψ.symm W := hψ_symm_sm.mono hW_sub
  have hΨ0 : ψ.symm (0, x₀) = (0, z₀) := by rw [← hΦ0]; exact ψ.left_inv h0_ψsrc
  -- Symmetry `ψ.symm (-y, x) = (-(ψ.symm (y, x)).1, (ψ.symm (y, x)).2)` on `W`
  have hΨ_sym : ∀ q ∈ W, ψ.symm (-q.1, q.2) = (-(ψ.symm q).1, (ψ.symm q).2) := by
    intro q hq
    have hp_src : ψ.symm q ∈ ψ.source := ψ.map_target (hW_sub hq)
    have hp_B : ψ.symm q ∈ B_src := hp_src.2
    have hpm_B : (-(ψ.symm q).1, (ψ.symm q).2) ∈ B_src :=
      ⟨⟨by linarith [hp_B.1.2], by linarith [hp_B.1.1]⟩, hp_B.2⟩
    have hpm_src : (-(ψ.symm q).1, (ψ.symm q).2) ∈ ψ.source := ⟨(hB_sub hpm_B).1.1, hpm_B⟩
    have hΦ_eq : Φ (-(ψ.symm q).1, (ψ.symm q).2) = (-q.1, q.2) := by
      have hp_Q : ψ.symm q ∈ Q := (hB_sub hp_B).1.2
      have hri : Φ (ψ.symm q) = q := ψ.right_inv (hW_sub hq)
      exact Prod.ext
        ((hy_odd (ψ.symm q) hp_Q).trans (congrArg Neg.neg (congrArg Prod.fst hri)))
        ((hx_even (ψ.symm q) hp_Q).trans (congrArg Prod.snd hri))
    calc ψ.symm (-q.1, q.2)
        = ψ.symm (ψ (-(ψ.symm q).1, (ψ.symm q).2)) := by rw [← hΦ_eq]; rfl
      _ = (-(ψ.symm q).1, (ψ.symm q).2) := ψ.left_inv hpm_src
  -- Smooth Hadamard factorization `(ψ.symm q).1 = q.1 * α q` on half-box `W2`
  have hΨ1_zero : ∀ x ∈ Ioo (x₀ - ρ₁) (x₀ + ρ₁), (ψ.symm (0, x)).1 = 0 := fun x hx => by
    have h := congrArg Prod.fst (hΨ_sym (0, x) ⟨⟨by linarith, hρ₁⟩, hx⟩)
    rw [neg_zero] at h; linarith
  let ρ₂ : ℝ := ρ₁ / 2
  have hρ₂_eq : ρ₂ = ρ₁ / 2 := rfl
  have hρ₂ : 0 < ρ₂ := half_pos hρ₁
  let W2 : Set Plane := Ioo (-ρ₂) ρ₂ ×ˢ Ioo (x₀ - ρ₂) (x₀ + ρ₂)
  have hW2_open : IsOpen W2 := isOpen_Ioo.prod isOpen_Ioo
  have hW2_sub_W : W2 ⊆ W := fun q hq =>
    ⟨⟨by linarith [hq.1.1, hρ₁, hρ₂_eq], by linarith [hq.1.2, hρ₁, hρ₂_eq]⟩,
     ⟨by linarith [hq.2.1, hρ₁, hρ₂_eq], by linarith [hq.2.2, hρ₁, hρ₂_eq]⟩⟩
  let α : Plane → ℝ := fun p =>
    ∫ t in (0 : ℝ)..1, WeylMap.partialP 0 (fun q => (ψ.symm q).1) (t * p.1, p.2)
  have hhad := hadamard_div_fst_smooth (H := fun q => (ψ.symm q).1) (δ := ρ₁) (z₀ := x₀) hρ₁
    (ContinuousLinearMap.fst ℝ ℝ ℝ |>.contDiff.comp_contDiffOn hΨ_sm) hΨ1_zero
  have hα_sm : ContDiffOn ℝ ∞ α W2 := hhad.1
  have hα_eq : ∀ q ∈ W2, (ψ.symm q).1 = q.1 * α q := hhad.2.1
  -- Compute `α (0, x₀) = (∂_0 y_ext (0, z₀))⁻¹ > 0`
  have hα0_pos : 0 < α (0, x₀) := by
    have h0W2 : (0, x₀) ∈ W2 := ⟨⟨by linarith, hρ₂⟩, ⟨by linarith, by linarith⟩⟩
    have h0W : (0, x₀) ∈ W := hW2_sub_W h0W2
    have hcomp_id : (fun y : ℝ => y_ext (ψ.symm (y, x₀))) =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ρ₂) ρ₂ from ⟨by linarith, hρ₂⟩)] with y hy
      exact congrArg Prod.fst (ψ.right_inv (hW_sub (hW2_sub_W (show (y, x₀) ∈ W2 from ⟨hy, h0W2.2⟩))))
    have hderiv1 : HasDerivAt (fun y : ℝ => y_ext (ψ.symm (y, x₀))) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hcomp_id
    have hΨ1_d : HasDerivAt (fun y : ℝ => (ψ.symm (y, x₀)).1) (α (0, x₀)) 0 := by
      have hev : (fun y : ℝ => (ψ.symm (y, x₀)).1) =ᶠ[𝓝 (0 : ℝ)] fun y => y * α (y, x₀) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ρ₂) ρ₂ from ⟨by linarith, hρ₂⟩)] with y hy
        exact hα_eq (y, x₀) ⟨hy, h0W2.2⟩
      have hα_d : DifferentiableAt ℝ (fun y : ℝ => α (y, x₀)) 0 :=
        ((hα_sm.contDiffAt (hW2_open.mem_nhds h0W2)).comp 0
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have hm := (hasDerivAt_id (0 : ℝ)).mul hα_d.hasDerivAt
      simp only [one_mul, id_eq, zero_mul, add_zero] at hm
      exact hm.congr_of_eventuallyEq hev
    have hΨ2_d : HasDerivAt (fun y : ℝ => (ψ.symm (y, x₀)).2) 0 0 := by
      have hev : (fun y : ℝ => (ψ.symm (-y, x₀)).2) =ᶠ[𝓝 (0 : ℝ)] fun y => (ψ.symm (y, x₀)).2 := by
        filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ρ₁) ρ₁ from ⟨by linarith, hρ₁⟩)] with y hy
        have hs := congrArg Prod.snd (hΨ_sym (y, x₀) ⟨hy, h0W.2⟩)
        exact hs
      have h2_d : DifferentiableAt ℝ (fun y : ℝ => (ψ.symm (y, x₀)).2) 0 :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ |>.contDiff.comp_contDiffOn hΨ_sm).contDiffAt
          (hW_open.mem_nhds h0W) |>.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have h2_neg : HasDerivAt (fun y : ℝ => (ψ.symm (y, x₀)).2)
          (deriv (fun y : ℝ => (ψ.symm (y, x₀)).2) 0) (-0) := by
        rw [neg_zero]; exact h2_d.hasDerivAt
      have hneg0 : HasDerivAt (fun y : ℝ => (ψ.symm (-y, x₀)).2)
          (deriv (fun y : ℝ => (ψ.symm (y, x₀)).2) 0 * (-1)) 0 :=
        h2_neg.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      have hneg : HasDerivAt (fun y : ℝ => (ψ.symm (y, x₀)).2)
          (deriv (fun y : ℝ => (ψ.symm (y, x₀)).2) 0 * (-1)) 0 :=
        hneg0.congr_of_eventuallyEq hev.symm
      have heq := h2_d.hasDerivAt.unique hneg
      have h0 : deriv (fun y : ℝ => (ψ.symm (y, x₀)).2) 0 = 0 := by linarith
      simpa [h0] using h2_d.hasDerivAt
    have hΨd : HasDerivAt (fun y : ℝ => ψ.symm (y, x₀)) (α (0, x₀), 0) 0 :=
      hΨ1_d.prodMk hΨ2_d
    have hy_fd : HasFDerivAt y_ext (fderiv ℝ y_ext (0, z₀)) (ψ.symm (0, x₀)) := by
      rw [hΨ0]
      exact ((hy_sm.contDiffAt (hQ_open.mem_nhds h0z₀)).differentiableAt (by simp)).hasFDerivAt
    have hchain : HasDerivAt (fun y : ℝ => y_ext (ψ.symm (y, x₀)))
        (fderiv ℝ y_ext (0, z₀) (α (0, x₀), 0)) 0 :=
      hy_fd.comp_hasDerivAt (0 : ℝ) hΨd
    have hval : fderiv ℝ y_ext (0, z₀) (α (0, x₀), 0) = 1 := hchain.unique hderiv1
    have hsm : (α (0, x₀), (0 : ℝ)) = α (0, x₀) • dir 0 := by ext <;> simp [dir]
    rw [hsm, map_smul, smul_eq_mul] at hval
    have hprod : α (0, x₀) * WeylMap.partialP 0 y_ext (0, z₀) = 1 := hval
    nlinarith [hdy0, hprod]
  -- Positivity `(ψ.symm q).1 > 0` for `q ∈ (0, ρ₂) × (x₀ - ρ₂, x₀ + ρ₂)`
  have hΨ_pos : ∀ q ∈ Ioo 0 ρ₂ ×ˢ Ioo (x₀ - ρ₂) (x₀ + ρ₂), 0 < (ψ.symm q).1 := by
    intro q hq
    have hqW : q ∈ W := hW2_sub_W ⟨⟨by linarith [hq.1.1, hρ₂], hq.1.2⟩, hq.2⟩
    have hpQ : ψ.symm q ∈ Q := (hB_sub (ψ.map_target (hW_sub hqW)).2).1.2
    have hyq : y_ext (ψ.symm q) = q.1 := congrArg Prod.fst (ψ.right_inv (hW_sub hqW))
    rcases lt_trichotomy (ψ.symm q).1 0 with hlt | heq | hgt
    · have hneg_mem : (-(ψ.symm q).1, (ψ.symm q).2) ∈ Ioo 0 a ×ˢ Ioo c d :=
        ⟨⟨neg_pos.mpr hlt, by linarith [hpQ.1.1]⟩, hpQ.2⟩
      have hpos_neg := hy_pos _ hneg_mem
      rw [hy_odd _ hpQ, hyq] at hpos_neg
      linarith [hq.1.1]
    · have h0 : y_ext (ψ.symm q) = 0 := by
        have : ψ.symm q = (0, (ψ.symm q).2) := Prod.ext heq rfl
        rw [this]; exact hy0_zero _ hpQ.2
      rw [hyq] at h0; linarith [hq.1.1]
    · exact hgt
  -- Shrink `B_src` to a small symmetric box `(-r₁, r₁) × (z₀ - δ₁, z₀ + δ₁)` mapped into `W2`
  have hpre_open : IsOpen (B_src ∩ Φ ⁻¹' W2) :=
    (hΦ_sm.continuousOn.mono (fun p hp => (hB_sub hp).1.2)).isOpen_inter_preimage hB_open hW2_open
  have h0_pre : (0, z₀) ∈ B_src ∩ Φ ⁻¹' W2 :=
    ⟨h0_ψsrc.2, by change Φ (0, z₀) ∈ W2; rw [hΦ0]; exact ⟨⟨by linarith, hρ₂⟩, ⟨by linarith, by linarith⟩⟩⟩
  obtain ⟨r₁, hr₁, hball_pre⟩ := Metric.isOpen_iff.mp hpre_open (0, z₀) h0_pre
  have hB_r₁_sub : Ioo (-r₁) r₁ ×ˢ Ioo (z₀ - r₁) (z₀ + r₁) ⊆ B_src ∩ Φ ⁻¹' W2 := fun p hp =>
    hball_pre <| by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq, abs_lt] using hp.1,
        by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hr₁_le_a : r₁ ≤ a := by
    by_contra hgt; push Not at hgt
    have hmem2 : (a, z₀) ∈ Ioo (-r₁) r₁ ×ˢ Ioo (z₀ - r₁) (z₀ + r₁) :=
      ⟨⟨by linarith [ha, hr₁], hgt⟩, ⟨by linarith [hr₁], by linarith [hr₁]⟩⟩
    have hQ_a : (a, z₀) ∈ Q := (hB_sub (hB_r₁_sub hmem2).1).1.2
    linarith [hQ_a.1.2]
  have hIoo_sub : Ioo (z₀ - r₁) (z₀ + r₁) ⊆ Ioo c d := fun z hz =>
    (hB_sub (hB_r₁_sub (show ((0 : ℝ), z) ∈ Ioo (-r₁) r₁ ×ˢ Ioo (z₀ - r₁) (z₀ + r₁) from
      ⟨⟨by linarith, hr₁⟩, hz⟩)).1).1.2.2
  refine ⟨ρ₂, ρ₂, ψ.symm, α, hρ₂, hρ₂, hΨ_sm.mono hW2_sub_W, hα_sm, hα0_pos, hΨ0, ?_, hΨ_pos,
    r₁, r₁, hr₁, hr₁, hr₁_le_a, hIoo_sub, ?_⟩
  · intro q hq
    have hqW : q ∈ W := hW2_sub_W hq
    have hq_tgt : q ∈ ψ.target := hW_sub hqW
    have hp_src : ψ.symm q ∈ ψ.source := ψ.map_target hq_tgt
    have hri : Φ (ψ.symm q) = q := ψ.right_inv hq_tgt
    exact ⟨(hB_sub hp_src.2).1.2, congrArg Prod.fst hri, congrArg Prod.snd hri,
      hΨ_sym q hqW, hα_eq q hq⟩
  · intro p hp
    have hmem := hB_r₁_sub hp
    exact ⟨hmem.2, ψ.left_inv ⟨(hB_sub hmem.1).1.1, hmem.1⟩⟩

/-! ## 3. Elementary Polar Blow-Up Half-Disk Surjectivity at Corners & Horizon Poles -/

private lemma quadrant_hessian_at_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {q : Plane → WeylMap.BaseMat} {Y₀ x_ext : Plane → ℝ} {τ : ℝ}
    (hq_sm : ∀ i j, ContDiffOn ℝ ∞ (fun z => q z i j) (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hq_pos : ∀ z ∈ Ioo (-a) a ×ˢ Ioo (-b) b, WeylMap.IsPosDef2 (q z))
    (hq_r : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      q (-p.1, p.2) 0 0 = q p 0 0 ∧ q (-p.1, p.2) 1 1 = q p 1 1 ∧ q (-p.1, p.2) 0 1 = -q p 0 1)
    (hq_s : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      q (p.1, -p.2) 0 0 = q p 0 0 ∧ q (p.1, -p.2) 1 1 = q p 1 1 ∧ q (p.1, -p.2) 0 1 = -q p 0 1)
    (hY₀_sm : ContDiffOn ℝ ∞ Y₀ (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hx_sm : ContDiffOn ℝ ∞ x_ext (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hx_even : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      x_ext (-p.1, p.2) = x_ext p ∧ x_ext (p.1, -p.2) = x_ext p)
    (hx_hodge : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b, ∀ k : Fin 2,
      WeylMap.partialP k x_ext p = τ * WeylMap.hodgeStar q (fun u => u.1 * u.2 * Y₀ u) p k) :
    let A := Real.sqrt (q (0, 0) 0 0)
    let B := Real.sqrt (q (0, 0) 1 1)
    WeylMap.partialP 0 (WeylMap.partialP 0 x_ext) (0, 0) = -τ * (A / B) * Y₀ (0, 0) ∧
    WeylMap.partialP 1 (WeylMap.partialP 1 x_ext) (0, 0) = τ * (B / A) * Y₀ (0, 0) ∧
    WeylMap.partialP 1 (WeylMap.partialP 0 x_ext) (0, 0) = 0 ∧
    WeylMap.partialP 0 (WeylMap.partialP 1 x_ext) (0, 0) = 0 := by
  intro A B
  let Q : Set Plane := Ioo (-a) a ×ˢ Ioo (-b) b
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have h0Q : (0, 0) ∈ Q := ⟨⟨by linarith, ha⟩, ⟨by linarith, hb⟩⟩
  let y_ext : Plane → ℝ := fun u => u.1 * u.2 * Y₀ u
  have hy_sm : ContDiffOn ℝ ∞ y_ext Q := (contDiffOn_fst.mul contDiffOn_snd).mul hY₀_sm
  have hdx_r_line : ∀ r ∈ Ioo (-a) a,
      WeylMap.partialP 0 x_ext (r, 0) =
        -τ * Real.sqrt (q (r, 0) 0 0 / q (r, 0) 1 1) * (r * Y₀ (r, 0)) := by
    intro r hr
    have hrQ : (r, 0) ∈ Q := ⟨hr, ⟨by linarith, hb⟩⟩
    have hQr := hq_pos (r, 0) hrQ
    have hq01 : q (r, 0) 0 1 = 0 := by have := (hq_s (r, 0) hrQ).2.2; rw [neg_zero] at this; linarith
    have hq10 : q (r, 0) 1 0 = 0 := by rw [hQr.entry_symm, hq01]
    have hdet : (q (r, 0)).det = q (r, 0) 0 0 * q (r, 0) 1 1 := by
      simp [Matrix.det_fin_two, hq01, hq10]
    have hdy0_r : WeylMap.partialP 0 y_ext (r, 0) = 0 := by
      have hev : (fun u : ℝ => y_ext (u, 0)) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards with u; simp [y_ext]
      have hd : HasDerivAt (fun u : ℝ => y_ext (u, 0)) 0 r :=
        (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
      have hlin : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) (dir 0) r :=
        (hasDerivAt_id r).prodMk (hasDerivAt_const r (0 : ℝ))
      have h1 := ((hy_sm.contDiffAt (hQ_open.mem_nhds hrQ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hlin
      change HasDerivAt (fun u : ℝ => y_ext (u, 0)) (WeylMap.partialP 0 y_ext (r, 0)) r at h1
      exact h1.unique hd
    have hdy1_r : WeylMap.partialP 1 y_ext (r, 0) = r * Y₀ (r, 0) := by
      have hlin : HasDerivAt (fun s : ℝ => (r, s)) (dir 1) 0 :=
        (hasDerivAt_const (0 : ℝ) r).prodMk (hasDerivAt_id (0 : ℝ))
      have h1 := ((hy_sm.contDiffAt (hQ_open.mem_nhds hrQ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hlin
      change HasDerivAt (fun s : ℝ => y_ext (r, s)) (WeylMap.partialP 1 y_ext (r, 0)) 0 at h1
      have hY_d : DifferentiableAt ℝ (fun s : ℝ => Y₀ (r, s)) 0 :=
        ((hY₀_sm.contDiffAt (hQ_open.mem_nhds hrQ)).comp (0 : ℝ)
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have h2 : HasDerivAt (fun s : ℝ => y_ext (r, s)) (r * Y₀ (r, 0)) 0 := by
        have ha1 : HasDerivAt (fun s : ℝ => r * s) r 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
        have hm := ha1.mul hY_d.hasDerivAt
        simp only [mul_zero, zero_mul, add_zero] at hm
        exact hm
      exact h1.unique h2
    have hhodge : WeylMap.partialP 0 x_ext (r, 0) = τ * WeylMap.hodgeStar q y_ext (r, 0) 0 :=
      hx_hodge (r, 0) hrQ 0
    rw [hhodge]
    simp only [WeylMap.hodgeStar, hQr.inv_entry_10, hQr.inv_entry_11, hq01, neg_zero, zero_div,
      zero_mul, zero_add, hdy0_r, hdy1_r, hdet]
    have hsq : Real.sqrt (q (r, 0) 0 0 * q (r, 0) 1 1) * (q (r, 0) 0 0 / (q (r, 0) 0 0 * q (r, 0) 1 1)) =
        Real.sqrt (q (r, 0) 0 0 / q (r, 0) 1 1) := by
      have hp0 := hQr.pos00; have hp1 := hQr.pos11
      rw [Real.sqrt_mul hp0.le, Real.sqrt_div hp0.le]
      have hsq1 : Real.sqrt (q (r, 0) 1 1) ^ 2 = q (r, 0) 1 1 := Real.sq_sqrt hp1.le
      have h1ne : Real.sqrt (q (r, 0) 1 1) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
      field_simp [hp0.ne', hp1.ne', h1ne]; exact hsq1
    have hmul : -Real.sqrt (q (r, 0) 0 0 * q (r, 0) 1 1) * (q (r, 0) 0 0 / (q (r, 0) 0 0 * q (r, 0) 1 1) * (r * Y₀ (r, 0))) =
        -(Real.sqrt (q (r, 0) 0 0 * q (r, 0) 1 1) * (q (r, 0) 0 0 / (q (r, 0) 0 0 * q (r, 0) 1 1))) * (r * Y₀ (r, 0)) := by ring
    rw [hmul, hsq]; ring
  have hdx_s_line : ∀ s ∈ Ioo (-b) b,
      WeylMap.partialP 1 x_ext (0, s) =
        τ * Real.sqrt (q (0, s) 1 1 / q (0, s) 0 0) * (s * Y₀ (0, s)) := by
    intro s hs
    have hsQ : (0, s) ∈ Q := ⟨⟨by linarith, ha⟩, hs⟩
    have hQs := hq_pos (0, s) hsQ
    have hq01 : q (0, s) 0 1 = 0 := by have := (hq_r (0, s) hsQ).2.2; rw [neg_zero] at this; linarith
    have hq10 : q (0, s) 1 0 = 0 := by rw [hQs.entry_symm, hq01]
    have hdet : (q (0, s)).det = q (0, s) 0 0 * q (0, s) 1 1 := by
      simp [Matrix.det_fin_two, hq01, hq10]
    have hdy1_s : WeylMap.partialP 1 y_ext (0, s) = 0 := by
      have hev : (fun t : ℝ => y_ext (0, t)) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards with t; simp [y_ext]
      have hd : HasDerivAt (fun t : ℝ => y_ext (0, t)) 0 s :=
        (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
      have hlin : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) (dir 1) s :=
        (hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s)
      have h1 := ((hy_sm.contDiffAt (hQ_open.mem_nhds hsQ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hlin
      change HasDerivAt (fun t : ℝ => y_ext (0, t)) (WeylMap.partialP 1 y_ext (0, s)) s at h1
      exact h1.unique hd
    have hdy0_s : WeylMap.partialP 0 y_ext (0, s) = s * Y₀ (0, s) := by
      have hlin : HasDerivAt (fun u : ℝ => (u, s)) (dir 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s)
      have h1 := ((hy_sm.contDiffAt (hQ_open.mem_nhds hsQ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hlin
      change HasDerivAt (fun u : ℝ => y_ext (u, s)) (WeylMap.partialP 0 y_ext (0, s)) 0 at h1
      have hY_d : DifferentiableAt ℝ (fun u : ℝ => Y₀ (u, s)) 0 :=
        ((hY₀_sm.contDiffAt (hQ_open.mem_nhds hsQ)).comp (0 : ℝ)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      have h2 : HasDerivAt (fun u : ℝ => y_ext (u, s)) (s * Y₀ (0, s)) 0 := by
        have ha1 : HasDerivAt (fun u : ℝ => u * s) s 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const s
        have hm := ha1.mul hY_d.hasDerivAt
        simp only [zero_mul, add_zero] at hm
        exact hm
      exact h1.unique h2
    have hhodge : WeylMap.partialP 1 x_ext (0, s) = τ * WeylMap.hodgeStar q y_ext (0, s) 1 :=
      hx_hodge (0, s) hsQ 1
    rw [hhodge]
    simp only [WeylMap.hodgeStar, hQs.inv_entry_00, hQs.inv_entry_01, hq01, neg_zero, zero_div,
      zero_mul, add_zero, hdy0_s, hdy1_s, hdet]
    have hsq : Real.sqrt (q (0, s) 0 0 * q (0, s) 1 1) * (q (0, s) 1 1 / (q (0, s) 0 0 * q (0, s) 1 1)) =
        Real.sqrt (q (0, s) 1 1 / q (0, s) 0 0) := by
      have hp0 := hQs.pos00; have hp1 := hQs.pos11
      rw [Real.sqrt_mul hp0.le, Real.sqrt_div hp1.le]
      have hsq0 : Real.sqrt (q (0, s) 0 0) ^ 2 = q (0, s) 0 0 := Real.sq_sqrt hp0.le
      have h0ne : Real.sqrt (q (0, s) 0 0) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
      field_simp [hp0.ne', hp1.ne', h0ne]; exact hsq0
    rw [← mul_assoc (Real.sqrt _), hsq, mul_assoc]
  have hpx_sm : ∀ k : Fin 2, ContDiffOn ℝ ∞ (WeylMap.partialP k x_ext) Q := fun k p hp =>
    (((hx_sm.contDiffAt (hQ_open.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hd00 : WeylMap.partialP 0 (WeylMap.partialP 0 x_ext) (0, 0) = -τ * (A / B) * Y₀ (0, 0) := by
    have hlin : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) (dir 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hfd : HasFDerivAt (WeylMap.partialP 0 x_ext)
        (fderiv ℝ (WeylMap.partialP 0 x_ext) (0, 0)) ((fun r : ℝ => (r, (0 : ℝ))) 0) :=
      ((hpx_sm 0).contDiffAt (hQ_open.mem_nhds h0Q)).differentiableAt (by simp) |>.hasFDerivAt
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℝ))) (0 : ℝ) hfd hlin
    change HasDerivAt (fun r : ℝ => WeylMap.partialP 0 x_ext (r, 0))
      (WeylMap.partialP 0 (WeylMap.partialP 0 x_ext) (0, 0)) 0 at h1
    have hev : (fun r : ℝ => WeylMap.partialP 0 x_ext (r, 0)) =ᶠ[𝓝 (0 : ℝ)]
        fun r => r * (-τ * Real.sqrt (q (r, 0) 0 0 / q (r, 0) 1 1) * Y₀ (r, 0)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-a) a from ⟨by linarith, ha⟩)] with r hr
      rw [hdx_r_line r hr]; ring
    have hg_d : DifferentiableAt ℝ
        (fun r : ℝ => -τ * Real.sqrt (q (r, 0) 0 0 / q (r, 0) 1 1) * Y₀ (r, 0)) 0 := by
      have hline_sm : ContDiffAt ℝ ∞ (fun r : ℝ => (r, (0 : ℝ))) 0 :=
        contDiffAt_id.prodMk contDiffAt_const
      have hq0 : DifferentiableAt ℝ (fun r : ℝ => q (r, 0) 0 0) 0 :=
        (ContDiffAt.comp (f := fun r : ℝ => (r, (0 : ℝ))) (0 : ℝ)
          ((hq_sm 0 0).contDiffAt (hQ_open.mem_nhds h0Q)) hline_sm).differentiableAt (by simp)
      have hq1 : DifferentiableAt ℝ (fun r : ℝ => q (r, 0) 1 1) 0 :=
        (ContDiffAt.comp (f := fun r : ℝ => (r, (0 : ℝ))) (0 : ℝ)
          ((hq_sm 1 1).contDiffAt (hQ_open.mem_nhds h0Q)) hline_sm).differentiableAt (by simp)
      have hdiv : DifferentiableAt ℝ (fun r : ℝ => q (r, 0) 0 0 / q (r, 0) 1 1) 0 :=
        hq0.div hq1 (hq_pos (0, 0) h0Q).pos11.ne'
      have hsq : DifferentiableAt ℝ (fun r : ℝ => Real.sqrt (q (r, 0) 0 0 / q (r, 0) 1 1)) 0 :=
        (Real.hasDerivAt_sqrt (div_pos (hq_pos (0, 0) h0Q).pos00 (hq_pos (0, 0) h0Q).pos11).ne').differentiableAt.comp
          (0 : ℝ) hdiv
      have hY : DifferentiableAt ℝ (fun r : ℝ => Y₀ (r, 0)) 0 :=
        (ContDiffAt.comp (f := fun r : ℝ => (r, (0 : ℝ))) (0 : ℝ)
          (hY₀_sm.contDiffAt (hQ_open.mem_nhds h0Q)) hline_sm).differentiableAt (by simp)
      exact (hsq.const_mul (-τ)).mul hY
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul hg_d.hasDerivAt).congr_of_eventuallyEq hev
    simp only [one_mul, id_eq, zero_mul, add_zero] at h2
    have heq := h1.unique h2
    rw [Real.sqrt_div (hq_pos (0, 0) h0Q).pos00.le] at heq
    exact heq
  have hd11 : WeylMap.partialP 1 (WeylMap.partialP 1 x_ext) (0, 0) = τ * (B / A) * Y₀ (0, 0) := by
    have hlin : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) (dir 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have hfd : HasFDerivAt (WeylMap.partialP 1 x_ext)
        (fderiv ℝ (WeylMap.partialP 1 x_ext) (0, 0)) ((fun s : ℝ => ((0 : ℝ), s)) 0) :=
      ((hpx_sm 1).contDiffAt (hQ_open.mem_nhds h0Q)).differentiableAt (by simp) |>.hasFDerivAt
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((0 : ℝ), s)) (0 : ℝ) hfd hlin
    change HasDerivAt (fun s : ℝ => WeylMap.partialP 1 x_ext (0, s))
      (WeylMap.partialP 1 (WeylMap.partialP 1 x_ext) (0, 0)) 0 at h1
    have hev : (fun s : ℝ => WeylMap.partialP 1 x_ext (0, s)) =ᶠ[𝓝 (0 : ℝ)]
        fun s => s * (τ * Real.sqrt (q (0, s) 1 1 / q (0, s) 0 0) * Y₀ (0, s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-b) b from ⟨by linarith, hb⟩)] with s hs
      rw [hdx_s_line s hs]; ring
    have hg_d : DifferentiableAt ℝ
        (fun s : ℝ => τ * Real.sqrt (q (0, s) 1 1 / q (0, s) 0 0) * Y₀ (0, s)) 0 := by
      have hline_sm : ContDiffAt ℝ ∞ (fun s : ℝ => ((0 : ℝ), s)) 0 :=
        contDiffAt_const.prodMk contDiffAt_id
      have hq0 : DifferentiableAt ℝ (fun s : ℝ => q (0, s) 0 0) 0 := by
        have h := (((hq_sm 0 0).contDiffAt (hQ_open.mem_nhds h0Q)).comp (0 : ℝ) hline_sm).differentiableAt (by simp)
        exact h
      have hq1 : DifferentiableAt ℝ (fun s : ℝ => q (0, s) 1 1) 0 := by
        have h := (((hq_sm 1 1).contDiffAt (hQ_open.mem_nhds h0Q)).comp (0 : ℝ) hline_sm).differentiableAt (by simp)
        exact h
      have hdiv : DifferentiableAt ℝ (fun s : ℝ => q (0, s) 1 1 / q (0, s) 0 0) 0 :=
        hq1.div hq0 (hq_pos (0, 0) h0Q).pos00.ne'
      have hsq : DifferentiableAt ℝ (fun s : ℝ => Real.sqrt (q (0, s) 1 1 / q (0, s) 0 0)) 0 :=
        (Real.hasDerivAt_sqrt (div_pos (hq_pos (0, 0) h0Q).pos11 (hq_pos (0, 0) h0Q).pos00).ne').differentiableAt.comp
          (0 : ℝ) hdiv
      have hY : DifferentiableAt ℝ (fun s : ℝ => Y₀ (0, s)) 0 := by
        have h := ((hY₀_sm.contDiffAt (hQ_open.mem_nhds h0Q)).comp (0 : ℝ) hline_sm).differentiableAt (by simp)
        exact h
      exact (hsq.const_mul τ).mul hY
    have h2 := ((hasDerivAt_id (0 : ℝ)).mul hg_d.hasDerivAt).congr_of_eventuallyEq hev
    simp only [one_mul, id_eq, zero_mul, add_zero] at h2
    have heq := h1.unique h2
    rw [Real.sqrt_div (hq_pos (0, 0) h0Q).pos11.le] at heq
    exact heq
  have hd01 : WeylMap.partialP 1 (WeylMap.partialP 0 x_ext) (0, 0) = 0 := by
    have hev : (fun s : ℝ => WeylMap.partialP 0 x_ext (0, s)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-b) b from ⟨by linarith, hb⟩)] with s hs
      have hsQ : (0, s) ∈ Q := ⟨⟨by linarith, ha⟩, hs⟩
      have hd := (hx_sm.contDiffAt (hQ_open.mem_nhds hsQ)).differentiableAt (by simp)
      have hd_neg : DifferentiableAt ℝ x_ext (-0, s) := by rwa [neg_zero]
      have h1 := (partialP_refl_fst (c := 1) hQ_open hsQ hd_neg hd
        (fun u hu => by simpa using (hx_even u hu).1)).1
      rw [neg_zero] at h1; linarith
    have hlin : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) (dir 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
    have hfd : HasFDerivAt (WeylMap.partialP 0 x_ext)
        (fderiv ℝ (WeylMap.partialP 0 x_ext) (0, 0)) ((fun s : ℝ => ((0 : ℝ), s)) 0) :=
      ((hpx_sm 0).contDiffAt (hQ_open.mem_nhds h0Q)).differentiableAt (by simp) |>.hasFDerivAt
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((0 : ℝ), s)) (0 : ℝ) hfd hlin
    change HasDerivAt (fun s : ℝ => WeylMap.partialP 0 x_ext (0, s))
      (WeylMap.partialP 1 (WeylMap.partialP 0 x_ext) (0, 0)) 0 at h1
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have hd10 : WeylMap.partialP 0 (WeylMap.partialP 1 x_ext) (0, 0) = 0 := by
    rw [WeylMap.partialP_comm ((hx_sm.contDiffAt (hQ_open.mem_nhds h0Q)).of_le (by simp)) 0 1, hd01]
  exact ⟨hd00, hd11, hd01, hd10⟩

private lemma quadrant_polar_blowup {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {q : Plane → WeylMap.BaseMat} {Y₀ x_ext : Plane → ℝ} {τ : ℝ}
    (hq_sm : ∀ i j, ContDiffOn ℝ ∞ (fun z => q z i j) (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hq_pos : ∀ z ∈ Ioo (-a) a ×ˢ Ioo (-b) b, WeylMap.IsPosDef2 (q z))
    (hq_r : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      q (-p.1, p.2) 0 0 = q p 0 0 ∧ q (-p.1, p.2) 1 1 = q p 1 1 ∧ q (-p.1, p.2) 0 1 = -q p 0 1)
    (hq_s : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      q (p.1, -p.2) 0 0 = q p 0 0 ∧ q (p.1, -p.2) 1 1 = q p 1 1 ∧ q (p.1, -p.2) 0 1 = -q p 0 1)
    (hY₀_sm : ContDiffOn ℝ ∞ Y₀ (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hx_sm : ContDiffOn ℝ ∞ x_ext (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hx_even : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      x_ext (-p.1, p.2) = x_ext p ∧ x_ext (p.1, -p.2) = x_ext p)
    (hx_hodge : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b, ∀ k : Fin 2,
      WeylMap.partialP k x_ext p = τ * WeylMap.hodgeStar q (fun u => u.1 * u.2 * Y₀ u) p k)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ min a b) :
    let A := Real.sqrt (q (0, 0) 0 0)
    let B := Real.sqrt (q (0, 0) 1 1)
    let c₀ := Y₀ (0, 0) / (2 * A * B)
    let pol : Plane → Plane := fun rθ => (rθ.1 / A * Real.cos rθ.2, rθ.1 / B * Real.sin rθ.2)
    ∃ (r_max : ℝ) (Yt Xt : Plane → ℝ),
      0 < r_max ∧
      (∀ rθ ∈ Ioo (-r_max) r_max ×ˢ (Set.univ : Set ℝ),
        |(pol rθ).1| < ε ∧ |(pol rθ).2| < ε ∧ pol rθ ∈ Ioo (-a) a ×ˢ Ioo (-b) b) ∧
      ContDiffOn ℝ ∞ Yt (Ioo (-r_max) r_max ×ˢ Ioo (-(Real.pi + 1)) (Real.pi + 1)) ∧
      ContDiffOn ℝ ∞ Xt (Ioo (-r_max) r_max ×ˢ Ioo (-(Real.pi + 1)) (Real.pi + 1)) ∧
      (∀ r θ : ℝ, (pol (r, θ)).1 * (pol (r, θ)).2 * Y₀ (pol (r, θ)) = r ^ 2 * Yt (r, θ)) ∧
      (∀ p ∈ Ioo (-r_max) r_max ×ˢ Ioo (-(Real.pi + 1)) (Real.pi + 1),
        x_ext (pol p) - x_ext (0, 0) = p.1 ^ 2 * Xt p) ∧
      (∀ θ : ℝ, Yt (0, θ) = c₀ * Real.sin (2 * θ)) ∧
      (∀ θ ∈ Ioo (-(Real.pi + 1)) (Real.pi + 1), Xt (0, θ) = -τ * c₀ * Real.cos (2 * θ)) ∧
      (∀ r : ℝ, Yt (r, 0) = 0 ∧ Yt (r, Real.pi / 2) = 0) := by
  intro A B c₀ pol
  let Q : Set Plane := Ioo (-a) a ×ˢ Ioo (-b) b
  have hQ_open : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have h0Q : (0, 0) ∈ Q := ⟨⟨by linarith, ha⟩, ⟨by linarith, hb⟩⟩
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (hq_pos (0, 0) h0Q).pos00
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (hq_pos (0, 0) h0Q).pos11
  let r_big : ℝ := min (A * ε) (B * ε) / 2
  have hrbig_pos : 0 < r_big := half_pos (lt_min (mul_pos hA_pos hε_pos) (mul_pos hB_pos hε_pos))
  let r_max : ℝ := r_big / 4
  have hrmax_pos : 0 < r_max := div_pos hrbig_pos (by norm_num)
  have hpol_maps_big : ∀ rθ ∈ Ioo (-r_big) r_big ×ˢ (Set.univ : Set ℝ),
      |(pol rθ).1| < ε ∧ |(pol rθ).2| < ε ∧ pol rθ ∈ Q := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hr_abs : |r| < r_big := abs_lt.mpr hr
    have h1 : |r / A * Real.cos θ| < ε := by
      rw [abs_mul, abs_div, abs_of_pos hA_pos]
      have hle : |r| / A * |Real.cos θ| ≤ |r| / A := by
        nlinarith [Real.abs_cos_le_one θ, div_nonneg (abs_nonneg r) hA_pos.le]
      have hlt : |r| / A < ε := by
        rw [div_lt_iff₀ hA_pos]
        have hrm : r_big < A * ε := by
          dsimp only [r_big]
          have : min (A * ε) (B * ε) ≤ A * ε := min_le_left _ _
          linarith [mul_pos hA_pos hε_pos]
        linarith [hr_abs, hrm]
      exact lt_of_le_of_lt hle hlt
    have h2 : |r / B * Real.sin θ| < ε := by
      rw [abs_mul, abs_div, abs_of_pos hB_pos]
      have hle : |r| / B * |Real.sin θ| ≤ |r| / B := by
        nlinarith [Real.abs_sin_le_one θ, div_nonneg (abs_nonneg r) hB_pos.le]
      have hlt : |r| / B < ε := by
        rw [div_lt_iff₀ hB_pos]
        have hrm : r_big < B * ε := by
          dsimp only [r_big]
          have : min (A * ε) (B * ε) ≤ B * ε := min_le_right _ _
          linarith [mul_pos hB_pos hε_pos]
        linarith [hr_abs, hrm]
      exact lt_of_le_of_lt hle hlt
    have hεa : ε ≤ a := hε_le.trans (min_le_left _ _)
    have hεb : ε ≤ b := hε_le.trans (min_le_right _ _)
    exact ⟨h1, h2, ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩,
      ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩⟩⟩
  have hpol_maps : ∀ rθ ∈ Ioo (-r_max) r_max ×ˢ (Set.univ : Set ℝ),
      |(pol rθ).1| < ε ∧ |(pol rθ).2| < ε ∧ pol rθ ∈ Q := fun rθ hrθ =>
    hpol_maps_big rθ ⟨⟨by dsimp only [r_max] at hrθ; linarith [hrθ.1.1, hrbig_pos],
      by dsimp only [r_max] at hrθ; linarith [hrθ.1.2, hrbig_pos]⟩, trivial⟩
  have hpol_sm : ContDiff ℝ ∞ pol :=
    ((contDiff_fst.div_const A).mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      ((contDiff_fst.div_const B).mul (Real.contDiff_sin.comp contDiff_snd))
  let M_th : ℝ := Real.pi + 1
  have hMth_pos : 0 < M_th := by linarith [Real.pi_pos]
  let δ_sc : ℝ := 4 * M_th
  have hδsc_pos : 0 < δ_sc := by positivity
  let Wbox : Set Plane := Ioo (-r_max) r_max ×ˢ Ioo (-M_th) M_th
  let Yt : Plane → ℝ := fun rθ => Real.cos rθ.2 * Real.sin rθ.2 / (A * B) * Y₀ (pol rθ)
  have hYt_sm : ContDiffOn ℝ ∞ Yt Wbox :=
    (((Real.contDiff_cos.comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_snd)).div_const (A * B)).contDiffOn.mul
      (hY₀_sm.comp hpol_sm.contDiffOn (fun p hp => (hpol_maps p ⟨hp.1, trivial⟩).2.2))
  have hYt_eq : ∀ r θ : ℝ, (pol (r, θ)).1 * (pol (r, θ)).2 * Y₀ (pol (r, θ)) = r ^ 2 * Yt (r, θ) := fun r θ => by
    simp only [pol, Yt]; ring
  have hYt_zero : ∀ θ : ℝ, Yt (0, θ) = c₀ * Real.sin (2 * θ) := fun θ => by
    simp only [Yt, pol, zero_div, zero_mul, c₀, Real.sin_two_mul]; ring
  let U_big : Set Plane := Ioo (-r_big) r_big ×ˢ Set.univ
  let xPol : Plane → ℝ := fun rθ => x_ext (pol rθ) - x_ext (0, 0)
  have hxPol_sm_big : ContDiffOn ℝ ∞ xPol U_big :=
    (hx_sm.comp hpol_sm.contDiffOn (fun p hp => (hpol_maps_big p hp).2.2)).sub contDiffOn_const
  have hxPol_even_big : ∀ rθ ∈ U_big, xPol (-rθ.1, rθ.2) = xPol rθ := by
    rintro ⟨r, θ⟩ hrθ
    have hmem := (hpol_maps_big (r, θ) hrθ).2.2
    have h1 := (hx_even (pol (r, θ)) hmem).1
    have hmem' : (-(pol (r, θ)).1, (pol (r, θ)).2) ∈ Q :=
      ⟨⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩, hmem.2⟩
    have h2 := (hx_even (-(pol (r, θ)).1, (pol (r, θ)).2) hmem').2
    have hpeq : pol (-r, θ) = (-(pol (r, θ)).1, -(pol (r, θ)).2) := by
      ext <;> simp [pol, neg_div]
    simp only [xPol, hpeq, h2, h1]
  let sc : ℝ := r_big / δ_sc
  have hsc_pos : 0 < sc := div_pos hrbig_pos hδsc_pos
  have hsc_mul_δ : sc * δ_sc = r_big := div_mul_cancel₀ r_big hδsc_pos.ne'
  let xPol_sc : Plane → ℝ := fun uθ => xPol (sc * uθ.1, uθ.2)
  have hsc_maps : ∀ u : ℝ, u ∈ Ioo (-δ_sc) δ_sc → sc * u ∈ Ioo (-r_big) r_big := fun u hu =>
    ⟨by nlinarith [hu.1, hsc_pos, hsc_mul_δ], by nlinarith [hu.2, hsc_pos, hsc_mul_δ]⟩
  have hxPol_sc_sm : ContDiffOn ℝ ∞ xPol_sc (Ioo (-δ_sc) δ_sc ×ˢ Ioo (0 - δ_sc) (0 + δ_sc)) :=
    hxPol_sm_big.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun u hu => ⟨hsc_maps u.1 hu.1, trivial⟩)
  have hxPol_sc_d0 : ∀ θ ∈ Ioo (0 - δ_sc) (0 + δ_sc), WeylMap.partialP 0 xPol_sc (0, θ) = 0 := by
    intro θ hθ
    let B40 : Set Plane := Ioo (-δ_sc) δ_sc ×ˢ Ioo (0 - δ_sc) (0 + δ_sc)
    have hB40_open : IsOpen B40 := isOpen_Ioo.prod isOpen_Ioo
    have h0θ : ((0 : ℝ), θ) ∈ B40 := ⟨⟨by linarith, hδsc_pos⟩, hθ⟩
    have hd := (hxPol_sc_sm.contDiffAt (hB40_open.mem_nhds h0θ)).differentiableAt (by simp)
    have hd_neg : DifferentiableAt ℝ xPol_sc (-0, θ) := by rwa [neg_zero]
    have hev := partialP_refl_fst (c := 1) hB40_open h0θ hd_neg hd (fun u hu => by
      simp only [one_mul]
      change xPol (sc * (-u.1), u.2) = xPol (sc * u.1, u.2)
      rw [mul_neg]
      exact hxPol_even_big (sc * u.1, u.2) ⟨hsc_maps u.1 hu.1, trivial⟩)
    have h1 := hev.1; rw [neg_zero] at h1; linarith
  obtain ⟨Xt_sc, hXt_sc_sm, hXt_sc_eq⟩ := hadamard_div_fst_sq_smooth (δ := δ_sc) (z₀ := 0) hδsc_pos
    hxPol_sc_sm (fun θ _ => by simp [xPol_sc, xPol, pol]) hxPol_sc_d0
  let Xt : Plane → ℝ := fun rθ => sc⁻¹ ^ 2 * Xt_sc (sc⁻¹ * rθ.1, rθ.2)
  have hδ4_eq : δ_sc / 4 = M_th := by dsimp only [δ_sc]; ring
  have hsc_inv_bound : ∀ r ∈ Ioo (-r_max) r_max, sc⁻¹ * r ∈ Ioo (-(δ_sc / 4)) (δ_sc / 4) := by
    intro r hr
    have hinv : sc⁻¹ * r_max = δ_sc / 4 := by
      dsimp only [sc, r_max]; field_simp [hrbig_pos.ne', hδsc_pos.ne']
    exact ⟨by nlinarith [hr.1, inv_pos.mpr hsc_pos, hinv], by nlinarith [hr.2, inv_pos.mpr hsc_pos, hinv]⟩
  have hXt_sm : ContDiffOn ℝ ∞ Xt Wbox :=
    contDiffOn_const.mul (hXt_sc_sm.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun p hp => ⟨hsc_inv_bound p.1 hp.1,
        ⟨by rw [hδ4_eq]; linarith [hp.2.1], by rw [hδ4_eq]; linarith [hp.2.2]⟩⟩))
  have hXt_eq : ∀ p ∈ Wbox, xPol p = p.1 ^ 2 * Xt p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have h1 := hXt_sc_eq (sc⁻¹ * r, θ) ⟨hsc_inv_bound r hr,
      ⟨by rw [hδ4_eq]; linarith [hθ.1], by rw [hδ4_eq]; linarith [hθ.2]⟩⟩
    simp only [xPol_sc, mul_inv_cancel_left₀ hsc_pos.ne'] at h1
    rw [h1]; simp only [Xt]; ring
  obtain ⟨hd00, hd11, hd01, hd10⟩ := quadrant_hessian_at_zero ha hb hq_sm hq_pos hq_r hq_s
    hY₀_sm hx_sm hx_even hx_hodge
  have hpx_sm : ∀ k : Fin 2, ContDiffOn ℝ ∞ (WeylMap.partialP k x_ext) Q := fun k p hp =>
    (((hx_sm.contDiffAt (hQ_open.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hXt_zero : ∀ θ ∈ Ioo (-M_th) M_th, Xt (0, θ) = -τ * c₀ * Real.cos (2 * θ) := by
    intro θ hθ
    let v : Plane := (Real.cos θ / A, Real.sin θ / B)
    have hpol_d : ∀ r : ℝ, HasDerivAt (fun u : ℝ => pol (u, θ)) v r := fun r => by
      have h1 : HasDerivAt (fun u : ℝ => u / A * Real.cos θ) (Real.cos θ / A) r :=
        (((hasDerivAt_id r).div_const A).mul_const (Real.cos θ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u : ℝ => u / B * Real.sin θ) (Real.sin θ / B) r :=
        (((hasDerivAt_id r).div_const B).mul_const (Real.sin θ)).congr_deriv (by ring)
      exact h1.prodMk h2
    have h1d : ∀ r ∈ Ioo (-r_max) r_max,
        HasDerivAt (fun u : ℝ => xPol (u, θ))
          (v.1 * WeylMap.partialP 0 x_ext (pol (r, θ)) + v.2 * WeylMap.partialP 1 x_ext (pol (r, θ))) r := by
      intro r hr
      have hrQ : pol (r, θ) ∈ Q := (hpol_maps (r, θ) ⟨hr, trivial⟩).2.2
      have hc := (((hx_sm.contDiffAt (hQ_open.mem_nhds hrQ)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        r (hpol_d r)).sub_const (x_ext (0, 0))
      change HasDerivAt (fun u : ℝ => xPol (u, θ)) (fderiv ℝ x_ext (pol (r, θ)) v) r at hc
      refine hc.congr_deriv ?_
      rw [Bridges.fderiv_apply_plane]
    have h2d_lhs : HasDerivAt (deriv (fun u : ℝ => xPol (u, θ)))
        (v.1 ^ 2 * (-τ * (A / B) * Y₀ (0, 0)) + v.2 ^ 2 * (τ * (B / A) * Y₀ (0, 0))) 0 := by
      have hev : deriv (fun u : ℝ => xPol (u, θ)) =ᶠ[𝓝 (0 : ℝ)]
          fun r => v.1 * WeylMap.partialP 0 x_ext (pol (r, θ)) +
            v.2 * WeylMap.partialP 1 x_ext (pol (r, θ)) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-r_max) r_max from ⟨by linarith, hrmax_pos⟩)] with r hr
        exact (h1d r hr).deriv
      have hpol0 : pol (0, θ) = (0, 0) := by simp [pol]
      have hfd0 : HasFDerivAt (WeylMap.partialP 0 x_ext) (fderiv ℝ (WeylMap.partialP 0 x_ext) (0, 0)) (pol (0, θ)) := by
        rw [hpol0]; exact ((hpx_sm 0).contDiffAt (hQ_open.mem_nhds h0Q)).differentiableAt (by simp) |>.hasFDerivAt
      have hfd1 : HasFDerivAt (WeylMap.partialP 1 x_ext) (fderiv ℝ (WeylMap.partialP 1 x_ext) (0, 0)) (pol (0, θ)) := by
        rw [hpol0]; exact ((hpx_sm 1).contDiffAt (hQ_open.mem_nhds h0Q)).differentiableAt (by simp) |>.hasFDerivAt
      have ha0 := hfd0.comp_hasDerivAt (0 : ℝ) (hpol_d 0)
      change HasDerivAt (fun r : ℝ => WeylMap.partialP 0 x_ext (pol (r, θ)))
        (fderiv ℝ (WeylMap.partialP 0 x_ext) (0, 0) v) 0 at ha0
      have ha1 := hfd1.comp_hasDerivAt (0 : ℝ) (hpol_d 0)
      change HasDerivAt (fun r : ℝ => WeylMap.partialP 1 x_ext (pol (r, θ)))
        (fderiv ℝ (WeylMap.partialP 1 x_ext) (0, 0) v) 0 at ha1
      have hsum := (ha0.const_mul v.1).add (ha1.const_mul v.2)
      refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [Bridges.fderiv_apply_plane, Bridges.fderiv_apply_plane]
      rw [hd00, hd01, hd10, hd11]; ring
    have h2d_rhs : HasDerivAt (deriv (fun u : ℝ => xPol (u, θ))) (2 * Xt (0, θ)) 0 := by
      have hXt_1d : ContDiffOn ℝ ∞ (fun u : ℝ => Xt (u, θ)) (Ioo (-r_max) r_max) :=
        hXt_sm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun u hu => ⟨hu, hθ⟩)
      have h1d_r : ∀ r ∈ Ioo (-r_max) r_max,
          HasDerivAt (fun u : ℝ => xPol (u, θ))
            (2 * r * Xt (r, θ) + r ^ 2 * deriv (fun u : ℝ => Xt (u, θ)) r) r := by
        intro r hr
        have hev : (fun u : ℝ => xPol (u, θ)) =ᶠ[𝓝 r] fun u => u ^ 2 * Xt (u, θ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu using hXt_eq (u, θ) ⟨hu, hθ⟩
        have hXd := ((hXt_1d.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
        have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r) r := by simpa using (hasDerivAt_pow 2 r)
        exact (hsq.mul hXd).congr_of_eventuallyEq hev
      have hev_d : deriv (fun u : ℝ => xPol (u, θ)) =ᶠ[𝓝 (0 : ℝ)]
          fun r => 2 * r * Xt (r, θ) + r ^ 2 * deriv (fun u : ℝ => Xt (u, θ)) r := by
        filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-r_max) r_max from ⟨by linarith, hrmax_pos⟩)] with r hr
        exact (h1d_r r hr).deriv
      have hXt0_d := ((hXt_1d.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hrmax_pos⟩)).differentiableAt (by simp)).hasDerivAt
      have hXtd_d : DifferentiableAt ℝ (deriv (fun u : ℝ => Xt (u, θ))) 0 := by
        have hfd : ContDiffAt ℝ ∞ (fun u : ℝ => fderiv ℝ (fun w : ℝ => Xt (w, θ)) u (1 : ℝ)) 0 :=
          ((hXt_1d.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hrmax_pos⟩)).fderiv_right (m := ∞) (by simp)).clm_apply
            contDiffAt_const
        have hsm : ContDiffAt ℝ ∞ (deriv (fun u : ℝ => Xt (u, θ))) 0 := hfd
        exact hsm.differentiableAt (by simp)
      have ha1 : HasDerivAt (fun r : ℝ => 2 * r * Xt (r, θ)) (2 * Xt (0, θ)) 0 := by
        have h2r : HasDerivAt (fun r : ℝ => 2 * r) 2 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
        have hm := h2r.mul hXt0_d
        simp only [mul_zero, zero_mul, add_zero] at hm; exact hm
      have ha2 : HasDerivAt (fun r : ℝ => r ^ 2 * deriv (fun u : ℝ => Xt (u, θ)) r) 0 0 := by
        have hsq : HasDerivAt (fun r : ℝ => r ^ 2) 0 0 := by simpa using (hasDerivAt_pow 2 (0 : ℝ))
        have hm := hsq.mul hXtd_d.hasDerivAt
        simp only [zero_pow two_ne_zero, zero_mul, add_zero] at hm; exact hm
      have hsum := ha1.add ha2
      rw [add_zero] at hsum
      exact hsum.congr_of_eventuallyEq hev_d
    have h2eq := h2d_rhs.unique h2d_lhs
    have halg : v.1 ^ 2 * (-τ * (A / B) * Y₀ (0, 0)) + v.2 ^ 2 * (τ * (B / A) * Y₀ (0, 0)) =
        2 * (-τ * c₀ * Real.cos (2 * θ)) := by
      simp only [v, c₀, Real.cos_two_mul']
      field_simp [hA_pos.ne', hB_pos.ne']
      ring
    linarith [h2eq, halg]
  refine ⟨r_max, Yt, Xt, hrmax_pos, hpol_maps, hYt_sm, hXt_sm, hYt_eq, hXt_eq, hYt_zero, hXt_zero,
    fun r => ⟨by simp [Yt], by simp [Yt]⟩⟩

/-- **Quadrant half-disk surjectivity**: for any smooth 2-reflection harmonic conjugate pair
`(y_ext, x_ext)` on `(-a, a) × (-b, b)` with `y_ext(p, q₀) = p * q₀ * Y₀(p, q₀)` (`Y₀(0, 0) > 0`),
`x_ext` even in both variables, and `dx_ext = τ *_q dy_ext` (`τ = ±1`) for a smooth parity-even/odd
`IsPosDef2` metric `q`, EVERY arbitrarily small positive quadrant `(0, ε) × (0, ε)` maps onto a
full open half-disk `B((0, x_ext (0, 0)), ρ) ∩ {w | 0 < w.1}`. -/
theorem quadrant_halfDisk_surj {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {q : Plane → WeylMap.BaseMat} {Y₀ x_ext : Plane → ℝ} {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1)
    (hq_sm : ∀ i j, ContDiffOn ℝ ∞ (fun z => q z i j) (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hq_pos : ∀ z ∈ Ioo (-a) a ×ˢ Ioo (-b) b, WeylMap.IsPosDef2 (q z))
    (hq_r : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      q (-p.1, p.2) 0 0 = q p 0 0 ∧ q (-p.1, p.2) 1 1 = q p 1 1 ∧ q (-p.1, p.2) 0 1 = -q p 0 1)
    (hq_s : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      q (p.1, -p.2) 0 0 = q p 0 0 ∧ q (p.1, -p.2) 1 1 = q p 1 1 ∧ q (p.1, -p.2) 0 1 = -q p 0 1)
    (hY₀_sm : ContDiffOn ℝ ∞ Y₀ (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hY₀_pos : 0 < Y₀ (0, 0))
    (hx_sm : ContDiffOn ℝ ∞ x_ext (Ioo (-a) a ×ˢ Ioo (-b) b))
    (hx_even : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b,
      x_ext (-p.1, p.2) = x_ext p ∧ x_ext (p.1, -p.2) = x_ext p)
    (hx_hodge : ∀ p ∈ Ioo (-a) a ×ˢ Ioo (-b) b, ∀ k : Fin 2,
      WeylMap.partialP k x_ext p = τ * WeylMap.hodgeStar q (fun u => u.1 * u.2 * Y₀ u) p k)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ min a b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ w : Plane, 0 < w.1 → dist w (0, x_ext (0, 0)) < ρ →
      ∃ p ∈ Ioo 0 ε ×ˢ Ioo 0 ε, p.1 * p.2 * Y₀ p = w.1 ∧ x_ext p = w.2 := by
  let Q : Set Plane := Ioo (-a) a ×ˢ Ioo (-b) b
  have h0Q : (0, 0) ∈ Q := ⟨⟨by linarith, ha⟩, ⟨by linarith, hb⟩⟩
  have hτ_sq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  let A : ℝ := Real.sqrt (q (0, 0) 0 0)
  let B : ℝ := Real.sqrt (q (0, 0) 1 1)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (hq_pos (0, 0) h0Q).pos00
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (hq_pos (0, 0) h0Q).pos11
  let c₀ : ℝ := Y₀ (0, 0) / (2 * A * B)
  have hc₀_pos : 0 < c₀ := div_pos hY₀_pos (by positivity)
  let pol : Plane → Plane := fun rθ => (rθ.1 / A * Real.cos rθ.2, rθ.1 / B * Real.sin rθ.2)
  obtain ⟨r_max, Yt, Xt, hrmax_pos, hpol_maps, hYt_sm, hXt_sm, hYt_eq, hXt_eq, hYt_zero, hXt_zero, hYt_bdy⟩ :=
    quadrant_polar_blowup ha hb hq_sm hq_pos hq_r hq_s hY₀_sm hx_sm hx_even hx_hodge hε_pos hε_le
  let M_th : ℝ := Real.pi + 1
  let Wbox : Set Plane := Ioo (-r_max) r_max ×ˢ Ioo (-M_th) M_th
  have hWbox_open : IsOpen Wbox := isOpen_Ioo.prod isOpen_Ioo
  let Psq : Plane → ℝ := fun rθ => Yt rθ ^ 2 + Xt rθ ^ 2
  let Urot : Plane → ℝ := fun rθ =>
    (-τ * Xt rθ) * Real.cos (2 * rθ.2) + Yt rθ * Real.sin (2 * rθ.2)
  let Vrot : Plane → ℝ := fun rθ =>
    -(-τ * Xt rθ) * Real.sin (2 * rθ.2) + Yt rθ * Real.cos (2 * rθ.2)
  have hUrot_0 : ∀ θ ∈ Ioo (-M_th) M_th, Urot (0, θ) = c₀ := fun θ hθ => by
    simp only [Urot, hYt_zero θ, hXt_zero θ hθ]
    have h1 : -τ * (-τ * c₀ * Real.cos (2 * θ)) = c₀ * Real.cos (2 * θ) := by
      calc -τ * (-τ * c₀ * Real.cos (2 * θ)) = (τ * τ) * c₀ * Real.cos (2 * θ) := by ring
        _ = c₀ * Real.cos (2 * θ) := by rw [hτ_sq, one_mul]
    rw [h1]
    calc c₀ * Real.cos (2 * θ) * Real.cos (2 * θ) + c₀ * Real.sin (2 * θ) * Real.sin (2 * θ)
        = c₀ * (Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2) := by ring
      _ = c₀ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hPsq_0 : ∀ θ ∈ Ioo (-M_th) M_th, Psq (0, θ) = c₀ ^ 2 := fun θ hθ => by
    simp only [Psq, hYt_zero θ, hXt_zero θ hθ]
    calc (c₀ * Real.sin (2 * θ)) ^ 2 + (-τ * c₀ * Real.cos (2 * θ)) ^ 2
        = c₀ ^ 2 * Real.sin (2 * θ) ^ 2 + (τ * τ) * c₀ ^ 2 * Real.cos (2 * θ) ^ 2 := by ring
      _ = c₀ ^ 2 * (Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2) := by rw [hτ_sq, one_mul]; ring
      _ = c₀ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hUrot_cont : ContinuousOn Urot Wbox :=
    ((continuousOn_const.mul hXt_sm.continuousOn).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).continuousOn).add
      (hYt_sm.continuousOn.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd)).continuousOn)
  have hPsq_sm : ContDiffOn ℝ ∞ Psq Wbox := (hYt_sm.pow 2).add (hXt_sm.pow 2)
  have hpi_sub : Icc (0 : ℝ) (Real.pi / 2) ⊆ Ioo (-M_th) M_th := fun θ hθ =>
    ⟨by dsimp only [M_th]; linarith [hθ.1, Real.pi_pos],
     by dsimp only [M_th]; linarith [hθ.2, Real.pi_pos]⟩
  have hcompact_pos : ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ < r_max ∧
      ∀ r ∈ Icc (-r₂) r₂, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
        c₀ / 2 < Urot (r, θ) ∧ c₀ ^ 2 / 4 < Psq (r, θ) := by
    have hpt : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), ∃ δ > 0,
        ∀ p ∈ Metric.ball ((0 : ℝ), θ) δ, p ∈ Wbox ∧ c₀ / 2 < Urot p ∧ c₀ ^ 2 / 4 < Psq p := by
      intro θ hθ
      have h0θ : ((0 : ℝ), θ) ∈ Wbox := ⟨⟨by linarith, hrmax_pos⟩, hpi_sub hθ⟩
      have hU_at := hUrot_cont.continuousAt (hWbox_open.mem_nhds h0θ)
      have hP_at := hPsq_sm.continuousOn.continuousAt (hWbox_open.mem_nhds h0θ)
      have hU_lt : c₀ / 2 < Urot (0, θ) := by rw [hUrot_0 θ (hpi_sub hθ)]; linarith
      have hP_lt : c₀ ^ 2 / 4 < Psq (0, θ) := by rw [hPsq_0 θ (hpi_sub hθ)]; nlinarith [sq_pos_of_pos hc₀_pos]
      have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), θ), p ∈ Wbox ∧ c₀ / 2 < Urot p ∧ c₀ ^ 2 / 4 < Psq p := by
        filter_upwards [hWbox_open.mem_nhds h0θ,
          hU_at.eventually (Ioi_mem_nhds hU_lt),
          hP_at.eventually (Ioi_mem_nhds hP_lt)]
          with p h1 h2 h3 using ⟨h1, h2, h3⟩
      exact Metric.eventually_nhds_iff.mp hev
    choose δ hδ_pos hδ_prop using hpt
    have hcov : Icc (0 : ℝ) (Real.pi / 2) ⊆ ⋃ θ : Icc (0 : ℝ) (Real.pi / 2), Metric.ball θ.1 (δ θ.1 θ.2 / 2) :=
      fun θ hθ => Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self (half_pos (hδ_pos θ hθ))⟩
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
      (fun θ : Icc (0 : ℝ) (Real.pi / 2) => Metric.ball θ.1 (δ θ.1 θ.2 / 2))
      (fun _ => Metric.isOpen_ball) hcov
    have ht_ne : t.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, by positivity⟩
      have := ht h0; simp [h] at this
    let δ_min := t.inf' ht_ne (fun θ => δ θ.1 θ.2 / 2)
    have hδmin_pos : 0 < δ_min :=
      (Finset.lt_inf'_iff ht_ne).mpr fun θ _ => half_pos (hδ_pos θ.1 θ.2)
    refine ⟨min (δ_min / 2) (r_max / 2), lt_min (half_pos hδmin_pos) (half_pos hrmax_pos),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrmax_pos), fun r hr θ hθ => ?_⟩
    obtain ⟨θi, hθi_t, hθ_ball⟩ := Set.mem_iUnion₂.mp (ht hθ)
    have hdist : dist ((r, θ) : Plane) (0, θi.1) < δ θi.1 θi.2 := by
      rw [Prod.dist_eq, max_lt_iff]
      have hle : δ_min ≤ δ θi.1 θi.2 / 2 := Finset.inf'_le _ hθi_t
      have hr_le : |r| ≤ min (δ_min / 2) (r_max / 2) := abs_le.mpr hr
      refine ⟨?_, (Metric.mem_ball.mp hθ_ball).trans (half_lt_self (hδ_pos θi.1 θi.2))⟩
      rw [Real.dist_eq, sub_zero]
      linarith [hr_le, min_le_left (δ_min / 2) (r_max / 2), hle, hδ_pos θi.1 θi.2]
    exact (hδ_prop θi.1 θi.2 (r, θ) hdist).2
  obtain ⟨r₂, hr₂_pos, hr₂_lt, hU_P_pos⟩ := hcompact_pos
  let Pstar : Plane → ℝ := fun rθ => Real.sqrt (Psq rθ)
  let S : Plane → ℝ := fun rθ => rθ.1 * Real.sqrt (Pstar rθ)
  let A_ang : Plane → ℝ := fun rθ => 2 * rθ.2 + Real.arctan (Vrot rθ / Urot rθ)
  have hPstar_pos : ∀ r ∈ Icc (-r₂) r₂, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < Pstar (r, θ) :=
    fun r hr θ hθ => Real.sqrt_pos.mpr (lt_trans (by positivity) (hU_P_pos r hr θ hθ).2)
  have hS_sm_at : ∀ r ∈ Ioo (-r₂) r₂, ∀ θ ∈ Ioo (-M_th) M_th, 0 < Psq (r, θ) →
      ContDiffAt ℝ 1 S (r, θ) := fun r hr θ hθ hPpos => by
    have hrθ_W : (r, θ) ∈ Wbox := ⟨⟨by linarith [hr.1, hr₂_lt], by linarith [hr.2, hr₂_lt]⟩, hθ⟩
    have hP_at : ContDiffAt ℝ 1 Psq (r, θ) := (hPsq_sm.contDiffAt (hWbox_open.mem_nhds hrθ_W)).of_le (by simp)
    have hPs_at : ContDiffAt ℝ 1 Pstar (r, θ) := (ContDiffAt.sqrt hP_at hPpos.ne')
    have hSrt_at : ContDiffAt ℝ 1 (fun p => Real.sqrt (Pstar p)) (r, θ) :=
      ContDiffAt.sqrt hPs_at (Real.sqrt_pos.mpr hPpos).ne'
    exact contDiffAt_fst.mul hSrt_at
  have hdrS_0 : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      WeylMap.partialP 0 S (0, θ) = Real.sqrt c₀ := by
    intro θ hθ
    have hPpos : 0 < Psq (0, θ) := lt_trans (by positivity) (hU_P_pos 0 ⟨by linarith, hr₂_pos.le⟩ θ hθ).2
    have hrθ_W : (0, θ) ∈ Wbox := ⟨⟨by linarith, hrmax_pos⟩, hpi_sub hθ⟩
    have hP_at : ContDiffAt ℝ 1 Psq (0, θ) := (hPsq_sm.contDiffAt (hWbox_open.mem_nhds hrθ_W)).of_le (by simp)
    have hPs_at : ContDiffAt ℝ 1 Pstar (0, θ) := ContDiffAt.sqrt hP_at hPpos.ne'
    have hSrt_d : DifferentiableAt ℝ (fun u : ℝ => Real.sqrt (Pstar (u, θ))) 0 :=
      ((ContDiffAt.sqrt hPs_at (Real.sqrt_pos.mpr hPpos).ne').comp (0 : ℝ)
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun u : ℝ => (u, θ)) (dir 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ)
    have h1 := ((hS_sm_at 0 ⟨by linarith, hr₂_pos⟩ θ (hpi_sub hθ) hPpos).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    change HasDerivAt (fun u : ℝ => S (u, θ)) (WeylMap.partialP 0 S (0, θ)) 0 at h1
    have h2 : HasDerivAt (fun u : ℝ => S (u, θ)) (Real.sqrt (Pstar (0, θ))) 0 := by
      have hm := (hasDerivAt_id (0 : ℝ)).mul hSrt_d.hasDerivAt
      simp only [one_mul, id_eq, zero_mul, add_zero] at hm
      exact hm
    have heq := h1.unique h2
    rw [heq]
    simp only [Pstar, hPsq_0 θ (hpi_sub hθ), Real.sqrt_sq hc₀_pos.le]
  have hS_deriv_lb : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
      (∀ r ∈ Icc 0 r₁, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun u : ℝ => S (u, θ)) (WeylMap.partialP 0 S (r, θ)) r ∧
        Real.sqrt c₀ / 2 ≤ WeylMap.partialP 0 S (r, θ)) ∧
      ContinuousOn S (Icc 0 r₁ ×ˢ Icc 0 (Real.pi / 2)) := by
    have hpt : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), ∃ δ > 0,
        ∀ p ∈ Metric.ball ((0 : ℝ), θ) δ,
          p ∈ Ioo (-r₂) r₂ ×ˢ Ioo (-M_th) M_th ∧ 0 < Psq p ∧
          Real.sqrt c₀ / 2 < WeylMap.partialP 0 S p := by
      intro θ hθ
      have h0θ_W : ((0 : ℝ), θ) ∈ Wbox := ⟨⟨by linarith, hrmax_pos⟩, hpi_sub hθ⟩
      have hP0 : 0 < Psq (0, θ) := lt_trans (by positivity) (hU_P_pos 0 ⟨by linarith, hr₂_pos.le⟩ θ hθ).2
      have hS1 := hS_sm_at 0 ⟨by linarith, hr₂_pos⟩ θ (hpi_sub hθ) hP0
      have hd_cont : ContinuousAt (WeylMap.partialP 0 S) (0, θ) :=
        ((hS1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
      have hP_cont : ContinuousAt Psq (0, θ) := hPsq_sm.continuousOn.continuousAt (hWbox_open.mem_nhds h0θ_W)
      have h0θ_R : ((0 : ℝ), θ) ∈ Ioo (-r₂) r₂ ×ˢ Ioo (-M_th) M_th := ⟨⟨by linarith, hr₂_pos⟩, hpi_sub hθ⟩
      have hd_lt : Real.sqrt c₀ / 2 < WeylMap.partialP 0 S (0, θ) := by
        rw [hdrS_0 θ hθ]; exact half_lt_self (Real.sqrt_pos.mpr hc₀_pos)
      have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), θ),
          p ∈ Ioo (-r₂) r₂ ×ˢ Ioo (-M_th) M_th ∧ 0 < Psq p ∧
          Real.sqrt c₀ / 2 < WeylMap.partialP 0 S p := by
        filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h0θ_R,
          hP_cont.eventually (Ioi_mem_nhds hP0),
          hd_cont.eventually (Ioi_mem_nhds hd_lt)]
          with p h1 h2 h3 using ⟨h1, h2, h3⟩
      exact Metric.eventually_nhds_iff.mp hev
    choose δ hδ_pos hδ_prop using hpt
    obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
      (fun θ : Icc (0 : ℝ) (Real.pi / 2) => Metric.ball θ.1 (δ θ.1 θ.2 / 2))
      (fun _ => Metric.isOpen_ball)
      (fun θ hθ => Set.mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self (half_pos (hδ_pos θ hθ))⟩)
    have ht_ne : t.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have := ht (show (0 : ℝ) ∈ Icc 0 (Real.pi / 2) from ⟨le_rfl, by positivity⟩); simp [h] at this
    let δ_min := t.inf' ht_ne (fun θ => δ θ.1 θ.2 / 2)
    have hδmin_pos : 0 < δ_min :=
      (Finset.lt_inf'_iff ht_ne).mpr fun θ _ => half_pos (hδ_pos θ.1 θ.2)
    let r₁ : ℝ := min (δ_min / 2) (r₂ / 2)
    have hr₁_pos : 0 < r₁ := lt_min (half_pos hδmin_pos) (half_pos hr₂_pos)
    have hr₁_lt : r₁ < r₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos)
    have hball_mem : ∀ r ∈ Icc 0 r₁, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
        (r, θ) ∈ Ioo (-r₂) r₂ ×ˢ Ioo (-M_th) M_th ∧ 0 < Psq (r, θ) ∧
        Real.sqrt c₀ / 2 < WeylMap.partialP 0 S (r, θ) := by
      intro r hr θ hθ
      obtain ⟨θi, hθi_t, hθ_ball⟩ := Set.mem_iUnion₂.mp (ht hθ)
      have hdist : dist ((r, θ) : Plane) (0, θi.1) < δ θi.1 θi.2 := by
        rw [Prod.dist_eq, max_lt_iff]
        have hle : δ_min ≤ δ θi.1 θi.2 / 2 := Finset.inf'_le _ hθi_t
        refine ⟨?_, (Metric.mem_ball.mp hθ_ball).trans (half_lt_self (hδ_pos θi.1 θi.2))⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        linarith [hr.2, min_le_left (δ_min / 2) (r₂ / 2), hle, hδ_pos θi.1 θi.2]
      exact hδ_prop θi.1 θi.2 (r, θ) hdist
    refine ⟨r₁, hr₁_pos, hr₁_lt, fun r hr θ hθ => ?_, ?_⟩
    · have hbm := hball_mem r hr θ hθ
      have hSm := hS_sm_at r hbm.1.1 θ hbm.1.2 hbm.2.1
      have hline : HasDerivAt (fun u : ℝ => (u, θ)) (dir 0) r :=
        (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
      have hd := (hSm.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hline
      change HasDerivAt (fun u : ℝ => S (u, θ)) (WeylMap.partialP 0 S (r, θ)) r at hd
      exact ⟨hd, hbm.2.2.le⟩
    · intro p hp
      have hbm := hball_mem p.1 hp.1 p.2 hp.2
      exact (hS_sm_at p.1 hbm.1.1 p.2 hbm.1.2 hbm.2.1).continuousAt.continuousWithinAt
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hS_deriv, hS_cont⟩ := hS_deriv_lb
  have hA_cont : ContinuousOn A_ang (Icc 0 r₁ ×ˢ Icc 0 (Real.pi / 2)) := by
    have hsub : Icc 0 r₁ ×ˢ Icc 0 (Real.pi / 2) ⊆ Wbox := fun p hp =>
      ⟨⟨by linarith [hp.1.1, hrmax_pos], by linarith [hp.1.2, hr₁_lt, hr₂_lt]⟩, hpi_sub hp.2⟩
    have hV_cont : ContinuousOn Vrot Wbox :=
      (((continuousOn_const.mul hXt_sm.continuousOn).neg).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_snd)).continuousOn).add
        (hYt_sm.continuousOn.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).continuousOn)
    refine (continuousOn_const.mul continuousOn_snd).add
      (Real.continuous_arctan.comp_continuousOn
        ((hV_cont.mono hsub).div (hUrot_cont.mono hsub) fun p hp =>
          (lt_trans (half_pos hc₀_pos)
            (hU_P_pos p.1 ⟨by linarith [hp.1.1, hr₂_pos], hp.1.2.trans hr₁_lt.le⟩ p.2 hp.2).1).ne'))
  have hA_0 : ∀ r ∈ Icc 0 r₁, A_ang (r, 0) = 0 := fun r _ => by
    simp [A_ang, Vrot, (hYt_bdy r).1]
  have hA_pi2 : ∀ r ∈ Icc 0 r₁, A_ang (r, Real.pi / 2) = Real.pi := fun r _ => by
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    simp [A_ang, Vrot, (hYt_bdy r).2, h2]
  have hpol_id : ∀ r ∈ Icc 0 r₁, ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      (pol (r, θ)).1 * (pol (r, θ)).2 * Y₀ (pol (r, θ)) = S (r, θ) ^ 2 * Real.sin (A_ang (r, θ)) ∧
      x_ext (pol (r, θ)) = x_ext (0, 0) - τ * S (r, θ) ^ 2 * Real.cos (A_ang (r, θ)) := by
    intro r hr θ hθ
    have hUpos : 0 < Urot (r, θ) :=
      lt_trans (half_pos hc₀_pos) (hU_P_pos r ⟨by linarith [hr.1, hr₂_pos], hr.2.trans hr₁_lt.le⟩ θ hθ).1
    have hPs_pos : 0 < Pstar (r, θ) := hPstar_pos r ⟨by linarith [hr.1, hr₂_pos], hr.2.trans hr₁_lt.le⟩ θ hθ
    have hUV_sq : Urot (r, θ) ^ 2 + Vrot (r, θ) ^ 2 = Psq (r, θ) := by
      simp only [Urot, Vrot, Psq]
      have hsc : Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      calc ((-τ * Xt (r, θ)) * Real.cos (2 * θ) + Yt (r, θ) * Real.sin (2 * θ)) ^ 2 +
            (-(-τ * Xt (r, θ)) * Real.sin (2 * θ) + Yt (r, θ) * Real.cos (2 * θ)) ^ 2
          = (Yt (r, θ) ^ 2 + (τ * τ) * Xt (r, θ) ^ 2) * (Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2) := by ring
        _ = Yt (r, θ) ^ 2 + Xt (r, θ) ^ 2 := by rw [hτ_sq, hsc, one_mul, mul_one]
    have hcos_at : Real.cos (Real.arctan (Vrot (r, θ) / Urot (r, θ))) = Urot (r, θ) / Pstar (r, θ) := by
      rw [Real.cos_arctan]
      have hdenom : Real.sqrt (1 + (Vrot (r, θ) / Urot (r, θ)) ^ 2) = Pstar (r, θ) / Urot (r, θ) := by
        rw [div_pow, show 1 + Vrot (r, θ) ^ 2 / Urot (r, θ) ^ 2 =
          (Urot (r, θ) ^ 2 + Vrot (r, θ) ^ 2) / Urot (r, θ) ^ 2 by field_simp [hUpos.ne'],
          hUV_sq, Real.sqrt_div (by positivity), Real.sqrt_sq hUpos.le]
      rw [hdenom, one_div_div]
    have hsin_at : Real.sin (Real.arctan (Vrot (r, θ) / Urot (r, θ))) = Vrot (r, θ) / Pstar (r, θ) := by
      rw [Real.sin_arctan]
      have hdenom : Real.sqrt (1 + (Vrot (r, θ) / Urot (r, θ)) ^ 2) = Pstar (r, θ) / Urot (r, θ) := by
        rw [div_pow, show 1 + Vrot (r, θ) ^ 2 / Urot (r, θ) ^ 2 =
          (Urot (r, θ) ^ 2 + Vrot (r, θ) ^ 2) / Urot (r, θ) ^ 2 by field_simp [hUpos.ne'],
          hUV_sq, Real.sqrt_div (by positivity), Real.sqrt_sq hUpos.le]
      rw [hdenom]; field_simp [hUpos.ne', hPs_pos.ne']
    have hSsq : S (r, θ) ^ 2 = r ^ 2 * Pstar (r, θ) := by
      simp only [S, mul_pow, Real.sq_sqrt hPs_pos.le]
    have hsc : Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hsinA : Pstar (r, θ) * Real.sin (A_ang (r, θ)) = Yt (r, θ) := by
      simp only [A_ang, Real.sin_add, hcos_at, hsin_at]
      field_simp [hPs_pos.ne']
      simp only [Urot, Vrot]
      calc (Real.sin (2 * θ) * (-τ * Xt (r, θ) * Real.cos (2 * θ) + Yt (r, θ) * Real.sin (2 * θ)) +
            Real.cos (2 * θ) * (-(-τ * Xt (r, θ)) * Real.sin (2 * θ) + Yt (r, θ) * Real.cos (2 * θ)))
          = Yt (r, θ) * (Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2) := by ring
        _ = Yt (r, θ) := by rw [hsc, mul_one]
    have hcosA : Pstar (r, θ) * Real.cos (A_ang (r, θ)) = -τ * Xt (r, θ) := by
      simp only [A_ang, Real.cos_add, hcos_at, hsin_at]
      field_simp [hPs_pos.ne']
      simp only [Urot, Vrot]
      calc (Real.cos (2 * θ) * (-τ * Xt (r, θ) * Real.cos (2 * θ) + Yt (r, θ) * Real.sin (2 * θ)) -
            Real.sin (2 * θ) * (-(-τ * Xt (r, θ)) * Real.sin (2 * θ) + Yt (r, θ) * Real.cos (2 * θ)))
          = (-τ * Xt (r, θ)) * (Real.sin (2 * θ) ^ 2 + Real.cos (2 * θ) ^ 2) := by ring
        _ = -τ * Xt (r, θ) := by rw [hsc, mul_one]
        _ = -(τ * Xt (r, θ)) := by ring
    have hWmem : (r, θ) ∈ Wbox := ⟨⟨by linarith [hr.1, hrmax_pos], by linarith [hr.2, hr₁_lt, hr₂_lt]⟩, hpi_sub hθ⟩
    constructor
    · rw [hYt_eq, hSsq, mul_assoc, hsinA]
    · have hx_eq := hXt_eq (r, θ) hWmem
      have h1 : x_ext (pol (r, θ)) = x_ext (0, 0) + r ^ 2 * Xt (r, θ) := by linarith
      rw [h1, hSsq]
      calc x_ext (0, 0) + r ^ 2 * Xt (r, θ)
          = x_ext (0, 0) - τ * r ^ 2 * (-τ * Xt (r, θ)) := by
              have hsq' : -(τ * r ^ 2 * (-τ * Xt (r, θ))) = (τ * τ) * r ^ 2 * Xt (r, θ) := by ring
              rw [hτ_sq, one_mul] at hsq'; linarith
        _ = x_ext (0, 0) - τ * (r ^ 2 * Pstar (r, θ)) * Real.cos (A_ang (r, θ)) := by
              rw [← hcosA]; ring
  let s₀ : ℝ := r₁ * Real.sqrt c₀ / 2
  have hs₀_pos : 0 < s₀ := by positivity
  let ρ : ℝ := s₀ ^ 2 / 2
  have hρ_pos : 0 < ρ := by positivity
  refine ⟨ρ, hρ_pos, fun w hw_pos hw_dist => ?_⟩
  let Rw : ℝ := Real.sqrt (w.1 ^ 2 + (w.2 - x_ext (0, 0)) ^ 2)
  have hRw_pos : 0 < Rw := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hw_pos, sq_nonneg (w.2 - x_ext (0, 0))])
  have hRw_lt : Rw < s₀ ^ 2 := by
    have hd1 : |w.1| < ρ := by
      have := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.dist_eq] at hw_dist)
      simpa [Real.dist_eq] using this
    have hd2 : |w.2 - x_ext (0, 0)| < ρ := by
      have := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.dist_eq] at hw_dist)
      simpa [Real.dist_eq] using this
    have hsq : w.1 ^ 2 + (w.2 - x_ext (0, 0)) ^ 2 < (2 * ρ) ^ 2 := by
      rw [← sq_abs w.1, ← sq_abs (w.2 - x_ext (0, 0))]
      nlinarith [hd1, hd2, abs_nonneg w.1, abs_nonneg (w.2 - x_ext (0, 0)), hρ_pos]
    calc Rw < Real.sqrt ((2 * ρ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 2 * ρ := Real.sqrt_sq (by positivity)
      _ = s₀ ^ 2 := by dsimp only [ρ]; ring
  let s : ℝ := Real.sqrt Rw
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hRw_pos
  have hs_sq : s ^ 2 = Rw := Real.sq_sqrt hRw_pos.le
  have hs_lt : s < s₀ := by
    have := Real.sqrt_lt_sqrt hRw_pos.le hRw_lt
    rwa [Real.sqrt_sq hs₀_pos.le] at this
  let c_ang : ℝ := -τ * (w.2 - x_ext (0, 0)) / Rw
  have hc_ang_lt : |c_ang| < 1 := by
    simp only [c_ang, abs_div, abs_mul, abs_neg, abs_of_pos hRw_pos]
    have hτ1 : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
    rw [hτ1, one_mul, div_lt_one hRw_pos]
    have hsq : (w.2 - x_ext (0, 0)) ^ 2 < Rw ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_pos hw_pos]
    rw [← sq_abs (w.2 - x_ext (0, 0))] at hsq
    nlinarith [abs_nonneg (w.2 - x_ext (0, 0)), hRw_pos]
  let α : ℝ := Real.arccos c_ang
  have hα_pos : 0 < α := Real.arccos_pos.mpr (abs_lt.mp hc_ang_lt).2
  have hα_lt : α < Real.pi := Real.arccos_lt_pi.mpr (abs_lt.mp hc_ang_lt).1
  have hcos_α : Real.cos α = c_ang := Real.cos_arccos (abs_lt.mp hc_ang_lt).1.le (abs_lt.mp hc_ang_lt).2.le
  have hsin_α : Real.sin α = w.1 / Rw := by
    rw [Real.sin_arccos, show 1 - c_ang ^ 2 = (w.1 / Rw) ^ 2 by
      simp only [c_ang]
      have hRw_sq : Rw ^ 2 = w.1 ^ 2 + (w.2 - x_ext (0, 0)) ^ 2 := Real.sq_sqrt (by positivity)
      field_simp [hRw_pos.ne']
      calc Rw ^ 2 - τ ^ 2 * (w.2 - x_ext (0, 0)) ^ 2
          = w.1 ^ 2 + (w.2 - x_ext (0, 0)) ^ 2 - (τ * τ) * (w.2 - x_ext (0, 0)) ^ 2 := by rw [hRw_sq]; ring
        _ = w.1 ^ 2 := by rw [hτ_sq]; ring,
      Real.sqrt_sq (div_nonneg hw_pos.le hRw_pos.le)]
  have hS_lb : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), ∀ a₁ b₁, 0 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ r₁ →
      Real.sqrt c₀ / 2 * (b₁ - a₁) ≤ S (b₁, θ) - S (a₁, θ) := by
    intro θ hθ a₁ b₁ ha₁ hab hb₁
    have hdiff : ∀ u ∈ uIcc a₁ b₁,
        HasDerivAt (fun t : ℝ => S (t, θ)) (WeylMap.partialP 0 S (u, θ)) u := fun u hu => by
      rw [Set.uIcc_of_le hab] at hu
      exact (hS_deriv u ⟨ha₁.trans hu.1, hu.2.trans hb₁⟩ θ hθ).1
    have hint_f : IntervalIntegrable (fun u => WeylMap.partialP 0 S (u, θ)) volume a₁ b₁ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      intro u hu
      have huI : u ∈ Icc 0 r₁ := ⟨ha₁.trans hu.1, hu.2.trans hb₁⟩
      have hPu : 0 < Psq (u, θ) := lt_trans (by positivity) (hU_P_pos u ⟨by linarith [huI.1, hr₂_pos], huI.2.trans hr₁_lt.le⟩ θ hθ).2
      have hS1 := hS_sm_at u ⟨by linarith [huI.1, hr₂_pos], lt_of_le_of_lt huI.2 hr₁_lt⟩ θ (hpi_sub hθ) hPu
      have hcont : ContinuousAt (WeylMap.partialP 0 S) ((fun t : ℝ => (t, θ)) u) :=
        ((hS1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
      have hline_c : ContinuousAt (fun t : ℝ => (t, θ)) u :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (f := fun t : ℝ => (t, θ)) hcont hline_c).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint_f
    rw [← hftc]
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_f
      (fun u hu => (hS_deriv u ⟨ha₁.trans hu.1, hu.2.trans hb₁⟩ θ hθ).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [hmono]
  have hex_rs : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), ∃ r ∈ Ioo 0 r₁, S (r, θ) = s := by
    intro θ hθ
    have h0 : S (0, θ) = 0 := by simp [S]
    have htop : s < S (r₁, θ) := by
      have h := hS_lb θ hθ 0 r₁ le_rfl hr₁_pos.le le_rfl
      rw [h0, sub_zero, sub_zero] at h
      calc s < s₀ := hs_lt
        _ = Real.sqrt c₀ / 2 * r₁ := by simp [s₀]; ring
        _ ≤ S (r₁, θ) := h
    have hcont_r : ContinuousOn (fun r : ℝ => S (r, θ)) (Icc 0 r₁) :=
      hS_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hr, hθ⟩)
    have hmem : s ∈ Icc (S (0, θ)) (S (r₁, θ)) := ⟨by linarith [h0, hs_pos], htop.le⟩
    obtain ⟨r, hr_cc, hr_eq⟩ := intermediate_value_Icc hr₁_pos.le hcont_r hmem
    have hr_pos : 0 < r := lt_of_le_of_ne hr_cc.1 (by rintro rfl; linarith [h0, hr_eq, hs_pos])
    have hr_lt : r < r₁ := lt_of_le_of_ne hr_cc.2 (by rintro rfl; linarith [htop, hr_eq])
    exact ⟨r, ⟨hr_pos, hr_lt⟩, hr_eq⟩
  let rs : ℝ → ℝ := fun θ =>
    if hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2) then (hex_rs θ hθ).choose else 0
  have hrs_mem : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), rs θ ∈ Ioo 0 r₁ ∧ S (rs θ, θ) = s := by
    intro θ hθ; simp only [rs, dite_eq_left_of_eq_true (eq_true hθ)]; exact (hex_rs θ hθ).choose_spec
  have hrs_cont : ContinuousOn rs (Icc 0 (Real.pi / 2)) := by
    intro θ₂ hθ₂
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    have hS_θ : ContinuousWithinAt (fun θ => S (rs θ₂, θ)) (Icc 0 (Real.pi / 2)) θ₂ :=
      (hS_cont (rs θ₂, θ₂) ⟨Ioo_subset_Icc_self (hrs_mem θ₂ hθ₂).1, hθ₂⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
        (fun θ hθ => ⟨Ioo_subset_Icc_self (hrs_mem θ₂ hθ₂).1, hθ⟩)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hS_θ (Real.sqrt c₀ / 2 * η)
      (mul_pos (half_pos (Real.sqrt_pos.mpr hc₀_pos)) hη)
    refine ⟨δ, hδ_pos, fun θ₁ hθ₁ hdist => ?_⟩
    have hSdiff : |S (rs θ₂, θ₁) - S (rs θ₂, θ₂)| < Real.sqrt c₀ / 2 * η := by
      simpa [Real.dist_eq] using hδ hθ₁ hdist
    have hS1 := (hrs_mem θ₁ hθ₁).2
    have hS2 := (hrs_mem θ₂ hθ₂).2
    have hbound : Real.sqrt c₀ / 2 * |rs θ₁ - rs θ₂| ≤ |S (rs θ₂, θ₁) - S (rs θ₂, θ₂)| := by
      rcases le_total (rs θ₁) (rs θ₂) with hle | hle
      · have h := hS_lb θ₁ hθ₁ (rs θ₁) (rs θ₂) (hrs_mem θ₁ hθ₁).1.1.le hle (hrs_mem θ₂ hθ₂).1.2.le
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have h1 : S (rs θ₂, θ₁) - S (rs θ₁, θ₁) = S (rs θ₂, θ₁) - S (rs θ₂, θ₂) := by rw [hS1, hS2]
        rw [h1] at h; exact h.trans (le_abs_self _)
      · have h := hS_lb θ₁ hθ₁ (rs θ₂) (rs θ₁) (hrs_mem θ₂ hθ₂).1.1.le hle (hrs_mem θ₁ hθ₁).1.2.le
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have h1 : S (rs θ₁, θ₁) - S (rs θ₂, θ₁) = -(S (rs θ₂, θ₁) - S (rs θ₂, θ₂)) := by rw [hS1, hS2]; ring
        rw [h1] at h; exact h.trans (neg_le_abs _)
    rw [Real.dist_eq]
    have hpos_c : 0 < Real.sqrt c₀ / 2 := half_pos (Real.sqrt_pos.mpr hc₀_pos)
    nlinarith [hbound, hSdiff, hpos_c]
  let g : ℝ → ℝ := fun θ => A_ang (rs θ, θ)
  have hg_cont : ContinuousOn g (Icc 0 (Real.pi / 2)) :=
    hA_cont.comp (hrs_cont.prodMk continuousOn_id)
      (fun θ hθ => ⟨Ioo_subset_Icc_self (hrs_mem θ hθ).1, hθ⟩)
  have hg0 : g 0 = 0 := hA_0 (rs 0) (Ioo_subset_Icc_self (hrs_mem 0 ⟨le_rfl, by positivity⟩).1)
  have hg1 : g (Real.pi / 2) = Real.pi :=
    hA_pi2 (rs (Real.pi / 2)) (Ioo_subset_Icc_self (hrs_mem (Real.pi / 2) ⟨by positivity, le_rfl⟩).1)
  obtain ⟨θ, hθ_cc, hθ_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2) hg_cont
    (show α ∈ Icc (g 0) (g (Real.pi / 2)) by rw [hg0, hg1]; exact ⟨hα_pos.le, hα_lt.le⟩)
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_cc.1 (by rintro rfl; linarith [hg0, hθ_eq, hα_pos])
  have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_ne hθ_cc.2 (by rintro rfl; linarith [hg1, hθ_eq, hα_lt])
  let r := rs θ
  have hr_oo : r ∈ Ioo 0 r₁ := (hrs_mem θ hθ_cc).1
  have hr_cc : r ∈ Icc 0 r₁ := Ioo_subset_Icc_self hr_oo
  have hpm := hpol_maps (r, θ) ⟨⟨by linarith [hr_oo.1, hrmax_pos], by linarith [hr_oo.2, hr₁_lt, hr₂_lt]⟩, trivial⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hp1_pos : 0 < (pol (r, θ)).1 := mul_pos (div_pos hr_oo.1 hA_pos) hcos_pos
  have hp2_pos : 0 < (pol (r, θ)).2 := mul_pos (div_pos hr_oo.1 hB_pos) hsin_pos
  have hpm1 : (pol (r, θ)).1 < ε := by have h := hpm.1; rwa [abs_of_pos hp1_pos] at h
  have hpm2 : (pol (r, θ)).2 < ε := by have h := hpm.2.1; rwa [abs_of_pos hp2_pos] at h
  refine ⟨pol (r, θ), ⟨⟨hp1_pos, hpm1⟩, ⟨hp2_pos, hpm2⟩⟩, ?_, ?_⟩
  · have hid := (hpol_id r hr_cc θ hθ_cc).1
    rw [(hrs_mem θ hθ_cc).2, hs_sq, show A_ang (r, θ) = α from hθ_eq, hsin_α] at hid
    calc (pol (r, θ)).1 * (pol (r, θ)).2 * Y₀ (pol (r, θ)) = Rw * (w.1 / Rw) := hid
      _ = w.1 := mul_div_cancel₀ _ hRw_pos.ne'
  · have hid := (hpol_id r hr_cc θ hθ_cc).2
    rw [(hrs_mem θ hθ_cc).2, hs_sq, show A_ang (r, θ) = α from hθ_eq, hcos_α] at hid
    dsimp only [c_ang] at hid
    have hmul : τ * Rw * (-τ * (w.2 - x_ext (0, 0)) / Rw) = -(τ * τ) * (w.2 - x_ext (0, 0)) := by
      rw [mul_div_assoc', show τ * Rw * (-τ * (w.2 - x_ext (0, 0))) =
        (-(τ * τ) * (w.2 - x_ext (0, 0))) * Rw by ring, mul_div_cancel_right₀ _ hRw_pos.ne']
    rw [hid, hmul, hτ_sq]; ring

/-! ## 4. Spacelikeness of Nonzero Axial Killing Vectors on `S.slice ∩ S.exterior` -/

/-- Any nonzero linear combination `a₁ Φ₁ + a₂ Φ₂` at a point `p₀ ∈ S.slice ∩ S.exterior` is
strictly spacelike (`0 < S.g.form p₀ V V`), because `S.slice` is `U(1)²`-invariant and
`S.sliceMarking` is a spacelike smooth embedding. -/
theorem axial_tangent_spacelike_on_slice (S : SmoothVacuumBlackHoleExterior)
    {p₀ : S.M} (hp₀_sl : p₀ ∈ S.slice) (hp₀_ext : p₀ ∈ S.exterior) (a₁ a₂ : ℝ)
    (hV_ne : a₁ • S.Φ₁ p₀ + a₂ • S.Φ₂ p₀ ≠ 0) :
    0 < S.g.form p₀ (a₁ • S.Φ₁ p₀ + a₂ • S.Φ₂ p₀) (a₁ • S.Φ₁ p₀ + a₂ • S.Φ₂ p₀) := by
  have hp₀_rng : p₀ ∈ Set.range S.sliceMarking.map := by
    rw [S.sliceMarking_range]; exact ⟨hp₀_sl, hp₀_ext⟩
  obtain ⟨q₀, hq₀⟩ := hp₀_rng
  let u := chartAt Coord4 q₀
  have hu_atlas : u ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord4) ∞ S.SliceInt :=
    IsManifold.chart_mem_maximalAtlas q₀
  have hq₀_src : q₀ ∈ u.source := mem_chart_source Coord4 q₀
  let c := chartAt Coord5 p₀
  have hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M :=
    IsManifold.chart_mem_maximalAtlas p₀
  have hp₀_src : p₀ ∈ c.source := mem_chart_source Coord5 p₀
  have hdim : Module.finrank ℝ (ℝ × Coord4) = Module.finrank ℝ Coord5 := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, Module.finrank_fin_fun]
  obtain ⟨W, e, hW_open, huq₀_W, hW_sub, _, h0_esrc, he_tgt, _, _, he_symm_sm, he_val⟩ :=
    S.sliceMarking.local_collar hdim u c hu_atlas hc_atlas hq₀_src (by rwa [hq₀])
  -- Define the axial orbit curve `γ(θ) = S.axialFlow (a₁ θ) (a₂ θ) p₀ ∈ S.slice ∩ S.exterior`
  let γ : ℝ → S.M := fun θ => S.axialFlow (a₁ * θ) (a₂ * θ) p₀
  have hmul_sm : ∀ a : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun θ : ℝ => a * θ) := fun a =>
    (contDiff_const.mul contDiff_id).contMDiff
  have harg_sm : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ∞
      (fun θ : ℝ => ((a₁ * θ, a₂ * θ), p₀)) :=
    ((hmul_sm a₁).prodMk (hmul_sm a₂)).prodMk contMDiff_const
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ γ := S.axial_smooth.comp harg_sm
  have hγ0 : γ 0 = p₀ := by simp [γ, S.axial_zero]
  have hγ_deriv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = a₁ • S.Φ₁ p₀ + a₂ • S.Φ₂ p₀ := by
    have h0eq : ((a₁ * (0 : ℝ), a₂ * (0 : ℝ)), p₀) = ((0, 0), p₀) := by simp
    have hax_d : MDifferentiableAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun p : (ℝ × ℝ) × S.M => S.axialFlow p.1.1 p.1.2 p.2) ((a₁ * (0 : ℝ), a₂ * (0 : ℝ)), p₀) := by
      rw [h0eq]; exact (S.axial_smooth ((0, 0), p₀)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (0 : ℝ) hax_d ((harg_sm (0 : ℝ)).mdifferentiableAt (by simp))
    have hlin : mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
        (fun θ : ℝ => ((a₁ * θ, a₂ * θ), p₀)) 0 (1 : ℝ) = ((a₁, a₂), 0) := by
      have hp1 := DFunLike.congr_fun
        (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
          (f := fun θ : ℝ => (a₁ * θ, a₂ * θ)) (g := fun _ : ℝ => p₀) (x := (0 : ℝ))
          (((hmul_sm a₁).prodMk (hmul_sm a₂) (0 : ℝ)).mdifferentiableAt (by simp))
          mdifferentiableAt_const) (1 : ℝ)
      have hp2 := DFunLike.congr_fun
        (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
          (f := fun θ : ℝ => a₁ * θ) (g := fun θ : ℝ => a₂ * θ) (x := (0 : ℝ))
          ((hmul_sm a₁ (0 : ℝ)).mdifferentiableAt (by simp))
          ((hmul_sm a₂ (0 : ℝ)).mdifferentiableAt (by simp))) (1 : ℝ)
      have hmul : ∀ a : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => a * θ) 0 (1 : ℝ) = a := fun a => by
        rw [mfderiv_eq_fderiv]
        have h := ((hasDerivAt_id' (0 : ℝ)).const_mul a).hasFDerivAt.fderiv
        change fderiv ℝ (fun θ : ℝ => a * θ) 0 (1 : ℝ) = a
        rw [h]; simp
      have hconst : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun _ : ℝ => p₀) 0 (1 : ℝ) = 0 := by
        rw [mfderiv_const]; rfl
      refine hp1.trans (Prod.ext (hp2.trans (Prod.ext (hmul a₁) (hmul a₂))) hconst)
    have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) =
        mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
          (fun p : (ℝ × ℝ) × S.M => S.axialFlow p.1.1 p.1.2 p.2) ((0, 0), p₀) ((a₁, a₂), 0) := by
      have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) =
        mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
          (fun p : (ℝ × ℝ) × S.M => S.axialFlow p.1.1 p.1.2 p.2) ((a₁ * 0, a₂ * 0), p₀)
          (mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
            (fun θ : ℝ => ((a₁ * θ, a₂ * θ), p₀)) 0 (1 : ℝ)) at h1
      rw [hlin] at h1
      have htr : ∀ (z : (ℝ × ℝ) × S.M) (_ : ((0, 0), p₀) = z) (w : (ℝ × ℝ) × Coord5),
          mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
            (fun p : (ℝ × ℝ) × S.M => S.axialFlow p.1.1 p.1.2 p.2) z w =
          mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
            (fun p : (ℝ × ℝ) × S.M => S.axialFlow p.1.1 p.1.2 p.2) ((0, 0), p₀) w := by
        rintro _ rfl _; rfl
      exact h1.trans (htr ((a₁ * 0, a₂ * 0), p₀) h0eq.symm ((a₁, a₂), 0))
    have hsplit : ((a₁, a₂), (0 : TangentSpace 𝓘(ℝ, Coord5) p₀)) =
        a₁ • (((1 : ℝ), (0 : ℝ)), (0 : TangentSpace 𝓘(ℝ, Coord5) p₀)) +
        a₂ • (((0 : ℝ), (1 : ℝ)), (0 : TangentSpace 𝓘(ℝ, Coord5) p₀)) := by
      ext <;> simp
    have hgen1 : mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun p : (ℝ × ℝ) × S.M => S.axialFlow p.1.1 p.1.2 p.2) ((0, 0), p₀) ((1, 0), 0) = S.Φ₁ p₀ := by
      rw [S.Φ₁_gen p₀]
      have hc := mfderiv_comp (0 : ℝ) ((S.axial_smooth ((0, 0), p₀)).mdifferentiableAt (by simp))
        ((mdifferentiableAt_id.prodMk mdifferentiableAt_const).prodMk mdifferentiableAt_const)
      have hv := DFunLike.congr_fun hc (1 : ℝ)
      have hld : mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
          (fun θ : ℝ => ((θ, (0 : ℝ)), p₀)) 0 (1 : ℝ) = ((1, 0), 0) := by
        have h1 := DFunLike.congr_fun (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          (I'' := 𝓘(ℝ, Coord5)) (f := fun θ : ℝ => (θ, (0 : ℝ))) (g := fun _ : ℝ => p₀) (x := (0 : ℝ))
          (mdifferentiableAt_id.prodMk mdifferentiableAt_const) mdifferentiableAt_const) (1 : ℝ)
        have h2 := DFunLike.congr_fun (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
          (f := (id : ℝ → ℝ)) (g := fun _ : ℝ => (0 : ℝ)) (x := (0 : ℝ))
          mdifferentiableAt_id mdifferentiableAt_const) (1 : ℝ)
        exact h1.trans (Prod.ext (h2.trans (Prod.ext (by rw [mfderiv_id]; rfl) (by rw [mfderiv_const]; rfl)))
          (by rw [mfderiv_const]; rfl))
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ 0 p₀) 0 (1 : ℝ) =
        mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
          (fun p : (ℝ × ℝ) × S.M => S.axialFlow p.1.1 p.1.2 p.2) ((0, 0), p₀)
          (mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
            (fun θ : ℝ => ((θ, (0 : ℝ)), p₀)) 0 (1 : ℝ)) at hv
      rw [hld] at hv; exact hv.symm
    have hgen2 : mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun p : (ℝ × ℝ) × S.M => S.axialFlow p.1.1 p.1.2 p.2) ((0, 0), p₀) ((0, 1), 0) = S.Φ₂ p₀ := by
      rw [S.Φ₂_gen p₀]
      have hc := mfderiv_comp (0 : ℝ) ((S.axial_smooth ((0, 0), p₀)).mdifferentiableAt (by simp))
        ((mdifferentiableAt_const.prodMk mdifferentiableAt_id).prodMk mdifferentiableAt_const)
      have hv := DFunLike.congr_fun hc (1 : ℝ)
      have hld : mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
          (fun θ : ℝ => (((0 : ℝ), θ), p₀)) 0 (1 : ℝ) = ((0, 1), 0) := by
        have h1 := DFunLike.congr_fun (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          (I'' := 𝓘(ℝ, Coord5)) (f := fun θ : ℝ => ((0 : ℝ), θ)) (g := fun _ : ℝ => p₀) (x := (0 : ℝ))
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id) mdifferentiableAt_const) (1 : ℝ)
        have h2 := DFunLike.congr_fun (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
          (f := fun _ : ℝ => (0 : ℝ)) (g := (id : ℝ → ℝ)) (x := (0 : ℝ))
          mdifferentiableAt_const mdifferentiableAt_id) (1 : ℝ)
        exact h1.trans (Prod.ext (h2.trans (Prod.ext (by rw [mfderiv_const]; rfl) (by rw [mfderiv_id]; rfl)))
          (by rw [mfderiv_const]; rfl))
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow 0 θ p₀) 0 (1 : ℝ) =
        mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
          (fun p : (ℝ × ℝ) × S.M => S.axialFlow p.1.1 p.1.2 p.2) ((0, 0), p₀)
          (mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
            (fun θ : ℝ => (((0 : ℝ), θ), p₀)) 0 (1 : ℝ)) at hv
      rw [hld] at hv; exact hv.symm
    rw [hval, hsplit, map_add, map_smul, map_smul, hgen1, hgen2]
  -- Lift `γ(θ)` continuously into `S.SliceInt` near `θ = 0` via `S.sliceMarking.embedded.isEmbedding`!
  have hγ_rng : ∀ θ : ℝ, γ θ ∈ Set.range S.sliceMarking.map := fun θ => by
    rw [S.sliceMarking_range]
    exact ⟨S.slice_axial (a₁ * θ) (a₂ * θ) p₀ hp₀_sl, axialFlow_mem_exterior S _ _ hp₀_ext⟩
  choose qγ hqγ using hγ_rng
  have hqγ0 : qγ 0 = q₀ := S.sliceMarking.embedded.isEmbedding.injective (by rw [hqγ 0, hγ0, hq₀])
  have hqγ_cont : Continuous qγ :=
    S.sliceMarking.embedded.isEmbedding.continuous_iff.mpr (by simpa [Function.comp_def, hqγ] using hγ_sm.continuous)
  -- For small `θ`, `u (qγ θ) ∈ W` and `(0, u (qγ θ)) ∈ e.source`, so `e.symm (c (γ θ)) = (0, u (qγ θ))`!
  have hpre_e : ∀ᶠ θ in 𝓝 (0 : ℝ),
      qγ θ ∈ u.source ∧ u (qγ θ) ∈ W ∧ (0, u (qγ θ)) ∈ e.source ∧ γ θ ∈ c.source := by
    have hq_nhd : ∀ᶠ θ in 𝓝 (0 : ℝ), qγ θ ∈ u.source :=
      hqγ_cont.continuousAt.preimage_mem_nhds (by rw [hqγ0]; exact u.open_source.mem_nhds hq₀_src)
    have hu_cont : ContinuousAt (fun θ => u (qγ θ)) 0 :=
      (u.continuousOn_toFun.continuousAt (by rw [hqγ0]; exact u.open_source.mem_nhds hq₀_src)).comp
        hqγ_cont.continuousAt
    have hW_nhd : ∀ᶠ θ in 𝓝 (0 : ℝ), u (qγ θ) ∈ W :=
      hu_cont.preimage_mem_nhds (by rw [hqγ0]; exact hW_open.mem_nhds huq₀_W)
    have he_nhd : ∀ᶠ θ in 𝓝 (0 : ℝ), (0, u (qγ θ)) ∈ e.source :=
      (continuousAt_const.prodMk hu_cont).preimage_mem_nhds (by rw [hqγ0]; exact e.open_source.mem_nhds h0_esrc)
    have hc_nhd : ∀ᶠ θ in 𝓝 (0 : ℝ), γ θ ∈ c.source :=
      hγ_sm.continuous.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact c.open_source.mem_nhds hp₀_src)
    filter_upwards [hq_nhd, hW_nhd, he_nhd, hc_nhd] with θ h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have he_symm_eq : (fun θ : ℝ => e.symm (c (γ θ))) =ᶠ[𝓝 (0 : ℝ)] fun θ => ((0 : ℝ), u (qγ θ)) := by
    filter_upwards [hpre_e] with θ ⟨h1, h2, h3, _⟩
    have hev : e (0, u (qγ θ)) = c (γ θ) := by
      rw [(he_val (u (qγ θ)) h2).1, SpacelikeMarking.parameter, u.left_inv h1, hqγ θ]
    rw [← hev, e.left_inv h3]
  -- Differentiate `c ∘ γ = e ∘ (e.symm ∘ c ∘ γ)` at `θ = 0`!
  have hcγ_at : ContDiffAt ℝ ∞ (fun θ => c (γ θ)) 0 :=
    ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by rwa [hγ0])).comp (0 : ℝ) (hγ_sm 0)).contDiffAt
  have he0_tgt : c (γ 0) ∈ e.target := by
    have hev : e (0, u q₀) = c p₀ := by
      rw [(he_val (u q₀) huq₀_W).1, SpacelikeMarking.parameter, u.left_inv hq₀_src, hq₀]
    rw [hγ0, ← hev]; exact e.map_source h0_esrc
  have hcomp_at : ContDiffAt ℝ ∞ (fun θ => e.symm (c (γ θ))) 0 :=
    (he_symm_sm.contDiffAt (e.open_target.mem_nhds he0_tgt)).comp (0 : ℝ) hcγ_at
  have huq_d : DifferentiableAt ℝ (fun θ => u (qγ θ)) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun θ : ℝ => ((0 : ℝ), u (qγ θ))) 0 :=
      hcomp_at.congr_of_eventuallyEq he_symm_eq.symm
    exact ((ContinuousLinearMap.snd ℝ ℝ Coord4).contDiff.contDiffAt.comp (0 : ℝ) h1).differentiableAt (by simp)
  let w₀ : Coord4 := deriv (fun θ => u (qγ θ)) 0
  have hpar_eq : (fun θ : ℝ => c (γ θ)) =ᶠ[𝓝 (0 : ℝ)] fun θ => S.sliceMarking.parameter u c (u (qγ θ)) := by
    filter_upwards [hpre_e] with θ ⟨h1, _, _, _⟩
    simp [SpacelikeMarking.parameter, u.left_inv h1, hqγ θ]
  have hcoord := S.sliceMarking.coordinates_smooth u c hu_atlas hc_atlas
    (u.map_source hq₀_src) (by rw [u.left_inv hq₀_src, hq₀]; exact hp₀_src)
  have hcoord_fd : HasFDerivAt (S.sliceMarking.parameter u c)
      (fderiv ℝ (S.sliceMarking.parameter u c) (u q₀)) (u (qγ 0)) := by
    rw [hqγ0]; exact (hcoord.1.differentiableAt (by simp)).hasFDerivAt
  have hderiv_par := hcoord_fd.comp_hasDerivAt (0 : ℝ) huq_d.hasDerivAt
  change HasDerivAt (fun θ => S.sliceMarking.parameter u c (u (qγ θ)))
    (fderiv ℝ (S.sliceMarking.parameter u c) (u q₀) w₀) 0 at hderiv_par
  have hderiv_cγ : HasDerivAt (fun θ => c (γ θ))
      (mvfderiv 𝓘(ℝ, Coord5) c p₀ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ))) 0 := by
    have hc_m := mvfderiv_comp_apply (0 : ℝ)
      ((contMDiffAt_of_mem_maximalAtlas hc_atlas (by rwa [hγ0])).mdifferentiableAt (by simp))
      ((hγ_sm 0).mdifferentiableAt (by simp)) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    rw [mvfderiv_eq_fderiv, hγ0] at hc_m
    have hd : HasDerivAt (fun θ => c (γ θ)) (fderiv ℝ (fun θ => c (γ θ)) 0 (1 : ℝ)) 0 :=
      (hcγ_at.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
    exact hd.congr_deriv hc_m
  have hmvf_eq : mvfderiv 𝓘(ℝ, Coord5) c p₀ (a₁ • S.Φ₁ p₀ + a₂ • S.Φ₂ p₀) =
      mvfderiv 𝓘(ℝ, Coord5) c p₀
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (u q₀) w₀)) := by
    have huniq := hderiv_cγ.unique (hderiv_par.congr_of_eventuallyEq hpar_eq)
    rw [hγ_deriv] at huniq
    rw [huniq, hcoord.2.2 w₀]
    have huq : u.symm (u q₀) = q₀ := u.left_inv hq₀_src
    have htr : ∀ (q' : S.SliceInt) (_ : q' = q₀) (v : Coord4),
        mvfderiv 𝓘(ℝ, Coord5) c (S.sliceMarking.map q')
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q' v) =
        mvfderiv 𝓘(ℝ, Coord5) c p₀
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ v) := by
      rintro _ rfl _; rw [hq₀]
    exact htr (u.symm (u q₀)) huq _
  -- Cancel `mvfderiv c p₀` using `c.symm`
  have hV_eq : a₁ • S.Φ₁ p₀ + a₂ • S.Φ₂ p₀ =
      mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (u q₀) w₀) := by
    have hinv_c : ∀ v : TangentSpace 𝓘(ℝ, Coord5) p₀,
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm (c p₀) (mvfderiv 𝓘(ℝ, Coord5) c p₀ v) = v := by
      intro v
      have hev : (c.symm : Coord5 → S.M) ∘ (c : S.M → Coord5) =ᶠ[𝓝 p₀] id :=
        Filter.mem_of_superset (c.open_source.mem_nhds hp₀_src) (fun z hz => c.left_inv hz)
      have hc1 := mfderiv_comp p₀
        ((contMDiffAt_symm_of_mem_maximalAtlas hc_atlas (c.map_source hp₀_src)).mdifferentiableAt (by simp))
        ((contMDiffAt_of_mem_maximalAtlas hc_atlas hp₀_src).mdifferentiableAt (by simp))
      have hv := DFunLike.congr_fun hc1 v
      rw [hev.mfderiv_eq, mfderiv_id] at hv
      exact hv.symm
    have h1 := congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c.symm (c p₀)) hmvf_eq
    rw [hinv_c, hinv_c] at h1
    exact h1
  -- Apply `S.sliceMarking.spacelike q₀`!
  let v_sl : TangentSpace 𝓘(ℝ, Coord4) q₀ := mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) u.symm (u q₀) w₀
  have hv_sl_ne : v_sl ≠ 0 := by
    intro h0; apply hV_ne; rw [hV_eq]; change mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) S.sliceMarking.map q₀ v_sl = 0
    rw [h0, map_zero]
  have hpos := S.sliceMarking.spacelike q₀ v_sl hv_sl_ne
  unfold LorentzianMetric.sliceFlat at hpos
  rw [hV_eq]
  have htr_g : ∀ (p₁ : S.M) (_ : p₁ = p₀) (w : Coord5),
      S.g.form p₀ w w = S.g.form p₁ w w := by
    rintro _ rfl _; rfl
  rw [htr_g (S.sliceMarking.map q₀) hq₀]
  exact hpos

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
